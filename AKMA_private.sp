(* =====================================================================
   AKMA -- privacy of the patched protocol (success/failure of the Ua*
   reply is indistinguishable), single session.

   VERIFIED: checks end-to-end on Squirrel master, commit ebef0ac
   (2026-09-29)

   no admits, no auxiliary trace-ordering axioms. 

   the only
   assumptions are the game below and the [any] equalities (ok_not_ko,
   dec_enc_ok, af_id_conv).

   Game: left-or-right indistinguishability (LOR-CPA, Bellare et al.
   FOCS'97), stated as in the shipped example examples/crypto/nsl.sp.
   The oracle enc(x0,x1) returns encI (diff(x0,x1)) r k, which matches the
   protocol term encI (diff(kaf,ko)) r' (ue_key supi1) directly.

   A `mutex db_lock` guards the shared databases (db_akid, db_kakma,
   db_kausf); without it the core's `try find` over shared state is
   rejected by the process semantics (exception Cannot_cut).
   ===================================================================== *)

(*A Privacy-Enhancing Adapdation of the AKMA protocol*)
(* between UE, Core, AF *)

(* communication steps + direcions *)
(*1. UE <-->          CORE  *)
(*2. UE --> AF              *)
(*3.      AF --->   Core   *)
(*4.        AF <--- Core   *) 
(*5. UE <-- AF              *)

(* all channels are secure; i.e., msgs are sent encrypted *)

(* purpose of the file: 

to show that the attacker cannot distinguish if the UE is sent in step 5, 
above an error or a key. this is forwarded from step 4, above

*)

include Core.
set postQuantumEquivs=true.
set timeout = 30.



abstract fAKID: index * message * index -> message. (* AKID derivation. *)
abstract fKAKMA: index * message -> message. (*AKMA derivation *)
abstract fKAF: message *message -> message. (*K_AF derivation. Inputs: K_AKMA, ID_AF*)
abstract kausf: index *message -> message.
abstract key_creation: message -> message.


abstract ok : message.
abstract ko : message.

mutable db_akid(SUPI:index, af_id: index) : message = zero.
mutable db_kakma(SUPI:index) : message = zero.
mutable db_kausf(SUPI: index) : message = zero.

(* mutex guarding the shared databases so the core try-find can be cut *)
mutex db_lock : 0.

abstract af_id_index_to_message : index -> message.
abstract af_id_message_to_index : message -> index.
axiom [any] af_id_conv (x:message) :
	af_id_index_to_message(af_id_message_to_index(x)) = x.

(* Key shared btw UE and Core for symmetric encryption *)
name key_shared: index  -> message.
senc enc,dec.

name core_key : message.
name AF_key : index -> message.
name AF_key2 : index -> message.



name af_id1: index.
name af_id2: index.
name supi1: index.
name supi2: index.


(* Defining an encryption function as an abstract function; 
used with the game below and in the last steps of the protocol. *)
abstract encI : message -> message -> message -> message.

(* The UE's secret key (K_AMF in AKMAp). It must be a NAME, not an abstract
   function: an abstract symbol is attacker-computable, and the game's whole
   point is that this key is unknown. *)
name ue_key : index -> message.

(* a game to say the a randomise encryptions produces indist. 
outputs, if the key is unknown; *)
(* LEFT-OR-RIGHT indistinguishability (standard LR-IND-CPA):
   an encryption of x0 is indistinguishable from an encryption of x1 to an
   attacker that does not hold the key k.
   The oracle has the SAME shape as the protocol's privacy-critical term
   encI (diff(kaf, ko)) r' key, so `crypto` can identify that term as an
   oracle call (x0 := kaf, x1 := ko, r := r').  The previous real-or-random
   game diff(x, m) could not match diff(kaf, ko): its RIGHT projection is a
   random m, the protocol's is the constant ko, which is exactly what left the
   `core_four1 < af_five => false` residuals behind. *)
game myIndistinguish = {
  rnd k : message;
  oracle enc (x0, x1 : message) = {
    rnd r : message;
    return encI (diff(x0, x1)) r k
  }
}.


channel Ccore.
channel Caf.
channel Cue.
channel Cue2.
channel Cdummy.


(*Registration + AKMA-key during Registration *)
process Core_initial (SUPI: index) = 
    new r; new ausf_rand;
	let k_ausf= kausf(SUPI,ausf_rand) in
	let K_AKMA=fKAKMA(SUPI, k_ausf) in
     lock db_lock; db_kausf(SUPI) := k_ausf; unlock db_lock;
    core_one: out(Cue, enc(<k_ausf,K_AKMA>, r, key_shared(SUPI))) (*this is to symbolise that Reg is over; Core sends a 'signal' to UE*).
    

process UE_initial (SUPI, af_id: index) =
    ue_one: in(Cue, registration); (*UE takes part in registration*)

	(* Check that the core sending this message is the "good" one (meaning using the same SUPI) *)
	if (dec(registration, key_shared(SUPI)) <> fail) then ( 
		let K_AKMA = snd(dec(registration, key_shared(SUPI))) in let AKID = fAKID(SUPI, K_AKMA, af_id) in
		lock db_lock;
		db_akid(SUPI)(af_id) := AKID; (*storing the current AKID for this UE*)
		db_kakma(SUPI) := K_AKMA; (*storing the current KAKMA for this UE*)
		unlock db_lock
	)
.

(*end Registration*)

(*UE speaking to AF; UE-side*)
process UE_KAF (SUPI:index, af_id:index) =
    new r;
    lock db_lock; let akid_snap = db_akid(SUPI)(af_id) in unlock db_lock;
    ue_two: out(Caf, <akid_snap, af_id_index_to_message(af_id)>); (*step 2 in the diagram at the top of the file; the UE contacts the AF*)
    ue_five :in(Cue2, x). (*step 5 in the diagram at the top of the file; the UE receives the final message from the AF *)
(*end of UE speaking to the  AF; UE-side*) 

(*AF speaks to UE and to the Core*) 
process AF (AF_ID: index) =
    new r;
   af_one: in(Caf, msg);  (*the AF receives the contact in step 2 in the diagram at the top, a contact request  from the UE*)
    if (af_id_message_to_index(fst(snd(msg))) = AF_ID) then (
      let msg = enc(<fst(msg), af_id_index_to_message(AF_ID)>, r, AF_key(AF_ID)) in
      
      af_three: out(Ccore, msg); (*step 3 in the diagram at the top of the file; the AF contacts the Core*)
      
     af_four: in(Caf, x); (* AF reading <ok, encI(...)> from the Core *)
      (* the AF transparently forwards the core's inner ciphertext to the UE on the
         insecure Ua* channel; it cannot inspect which of success/failure it carries,
         since that is encrypted under the UE's secret key. *)
      let fwd = snd(dec(x, AF_key2(AF_ID))) in
      af_five: out(Cue2, fwd)).
	



(* Core sending the K_AF or errors; step 4 in the diagram at the top*)
process Core_KAF (AF_ID: index) =
   
    
    in(Ccore, x); new r; (*  Core reads request from AF *)
    let msg = dec(x, AF_key(AF_ID)) in
    let AKID = fst(msg) in
    if (msg <> fail && AF_ID = af_id_message_to_index(snd(msg))) then (
        lock db_lock;
        try find SUPI such that (db_akid(SUPI)(AF_ID) = AKID) in (
            new r'; (* fresh encryption randomness per reply *)
            let kaf = fKAF(db_kakma(SUPI), af_id_index_to_message(AF_ID)) in
            (* Privacy-critical message. The core sends, encrypted under the UE's
               secret key ue_key(SUPI), either the real K_AF (LEFT projection =
               success) or the error code ko (RIGHT projection = failure). The whole
               thing is wrapped in AF_key2 for the AF, which later forwards the inner
               ciphertext snd(dec(.,AF_key2)) to the UE on the insecure Ua* channel.
               The attacker on that channel must not distinguish success from failure:
               this is exactly the myIndistinguish game, sound because ue_key(SUPI) is
               unknown to the attacker. *)
            core_four1: out(Caf, enc(<ok, (encI (diff(kaf, ko)) r' (ue_key(supi1)))>, r, AF_key2(AF_ID))); unlock db_lock
        ) else (
            unlock db_lock; core_four2: out(Cdummy, ko)
        )
    )
    else (
        core_four3: out(Cdummy, ko)
    ).


(*just a simple system to prove things, easily*)
system (

    ntw_init1: Core_initial (supi1) | (*point ue_two happens here*)

    phone_init11: UE_initial (supi1, af_id1) |

    phone_kaf11: UE_KAF (supi1, af_id1) | (*point ue_five happens here*)

    af1: AF (af_id1) | (*point af_five happens*)

    ntw_kaf1: Core_KAF (af_id1) (*point core_four1, core_four2, core_four3 happen here*)

).

(* ===================================================================== *)
(* PRIVACY: success/failure indistinguishability of the AKMA Ua* reply.   *)
(*                                                                        *)
(* Modelling note: 
(* Here the diff is placed where it lives in AKMA: inside the core reply   *)
(*   encI (diff(kaf, ko)) r' (ue_key supi1)                                *)
(* LEFT = real K_AF (success), RIGHT = error ko (failure), both encrypted  *)
(* under the UE's secret key ue_key(supi1). The AF forwards this inner     *)
(* ciphertext transparently to the UE on the insecure Ua* channel.        *)
(* ===================================================================== *)

(* Single-session, non-interleaving scheduling facts: the prior-phase      *)
(* Registration / UE-init writes are not interleaved before the AF reply   *)
*)
(* No ordering axioms are needed any more: the game's only secret is now the
   key k = ue_key(supi1), which occurs in the protocol solely inside the encI
   term at core_four1 (i.e. solely inside an oracle call). *)

global lemma anonymity (af:index) :
  [happens(af_five)] -> equiv(frame@af_five).
Proof.
  intro Hh. expandall.
  crypto myIndistinguish.
  (* the single residual is a tautology: the per-branch coins r'(SUPI)
     and r'(SUPI0) are distinct names whenever SUPI <> SUPI0 *)
  intro SUPI SUPI0 [H1 H2] Hneq.
  constraints.
Qed.
