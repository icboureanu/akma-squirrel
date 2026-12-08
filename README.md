# Computational Privacy Proofs of 5G AKMA in Squirrel

This repository contains [Squirrel](https://squirrel-prover.github.io/) proof
scripts that analyse the privacy of the 5G **AKMA** (Authentication and Key
Management for Applications) protocol in the **computational** model.

The work ports the symbolic (Dolev–Yao / Tamarin) privacy analysis of AKMA by
Boureanu et al. (*A Systematic Study of Practical & Formal Privacy in the 5G
AKMA Procedure*, IEEE EuroS&P 2025, DOI
[10.1109/EuroSP63326.2025.00010](https://doi.org/10.1109/EuroSP63326.2025.00010))
into Squirrel, which reasons in the computational model on top of the
Computationally-Complete Symbolic Attacker (CCSA) logic of Bana and Comon.

Two things are done here:

1. **Disprove** privacy on unpatched AKMA — an active attacker can desynchronise
   an honest UE and AF and, in doing so, link a specific UE (via its AKID) to a
   specific AF.
2. **Prove** privacy of a patched AKMA — the success/failure indication in the
   last protocol step is encrypted under a UE-only key and forwarded opaquely by
   the AF, so an attacker cannot distinguish success from failure.

---

## Files

| File | Purpose | Proof style | Status |
|------|---------|-------------|--------|
| `AKMA.sp` | Model of **unpatched** AKMA; disproves privacy via a reachability/linkability witness. | Reachability (built-in tactics) | **Closes fully — 0 admits, 0 auxiliary axioms** |
| `AKMA_private.sp` | Model of the **patched** AKMA; single-session privacy of the last-step reply. | Equivalence via a user-defined `crypto` game | **Closes fully — 0 admits, 0 auxiliary axioms** |
| `AKMA_private_replication.sp` | Same patched privacy property, **replicated** over unboundedly many subscribers/AFs. | Equivalence via a multi-user `crypto` game | **Closes fully — 0 admits, 0 auxiliary axioms** |

All three files begin with `include Core.` and were developed against a
Squirrel binary built from source at commit `1ce3981` (June 2026); the versions
in this repository were checked end-to-end (every lemma to Qed) against a
binary built from master at commit `ebef0ac` (September 2026).

---

## Requirements

- A Squirrel binary built from source at commit `ebef0ac` (September 2026),
  `1ce3981` (June 2026), or a nearby revision. The scripts use current syntax;
  in particular they rely on:
  - `mutex` declarations and `lock`/`unlock` for shared mutable state;
  - `set postQuantumEquivs=true.` (the modern replacement for the removed
    `PostQuantumSound` option) in the equivalence files;
  - user-defined `game { ... }` blocks and the `crypto` tactic.
- The standard `Core` library that ships with Squirrel (`include Core.`).

Consult the upstream Squirrel build instructions for your platform.

---

## Running the proofs

From the repository root, check each file with your Squirrel binary, e.g.:

```sh
squirrel AKMA.sp
squirrel AKMA_private.sp
squirrel AKMA_private_replication.sp
```

Every file should report all lemmas proved with **no** admits. In the two
privacy files, the `crypto` call leaves a single side condition — a tautology
on the per-reply randomness — which the script closes with the `constraints`
tactic.

Timeouts are set per file (`set timeout = 12.` in `AKMA.sp`, `= 30.` in the two
privacy files); increase them if your machine is slower.

---

## What each file models and proves

### `AKMA.sp` — disproving privacy (linkability via desynchronisation)

**Model.** Four roles — registration on the core and UE side (`Core_initial`,
`UE_initial`), the UE and AF running the AKMA key phase (`UE_KAF`, `AF`), and the
core issuing `K_AF` or an error (`Core_KAF`). The `Ua*` channel (UE↔AF) is
modelled as **insecure**; the registration and core↔AF channels are secure. The
last-step indication is abstracted to constants `ok`/`ko` (with axiom
`ok_not_ko`). An explicit `desync_attacker` process outputs `ko` on the same
`Ua*` channel the UE reads its final message from, making the attacker's
capability visible and trackable in proofs.

**Lemmas.**
- `reachability_init` — weak agreement for Registration (proved by `intctxt` on
  the UE↔core shared key).
- `kaf_reachability` — weak agreement between the AF and the core over the
  `K_AF` request (proved by `intctxt` on `AF_key`).
- `if_ok_then_ok` — helper: if the AF's last input is the core's success
  response, the AF takes the OK branch (proved from `dec(enc)=plaintext`).
- `desynchronisation` — an honest UE and AF that ran together can diverge (AF
  sends `ok`, UE's final input is `ko`), because the attacker injected `ko`.
- `explicit_linkability` — **the privacy attack**: in one run the AF succeeds,
  the attacker has read the UE's `<AKID, AF_ID>` on the insecure `Ua*` (formally
  `input@af(af_id) = att(frame@pred(af(af_id)))`, i.e. the attacker links this
  UE to this AF), and the UE is nonetheless desynchronised (`ko`).

**Assumptions used.** Only integrity of ciphertexts (`intctxt`) and the
encryption-correctness equation `dec(enc(x,y,k),k)=x` (`dec_enc_ok`). No unsound
axioms.

### `AKMA_private.sp` — single-session privacy of the patched reply

**Patch modelled.** The core encrypts the last-step indication under a UE-only
key (`ue_key(SUPI)`); the AF forwards the inner ciphertext transparently on the
insecure `Ua*` and cannot tell success from failure.

**Game.** A user-defined **left-or-right** game: the oracle takes two messages
and returns a randomised encryption of one of them, under a key the attacker
never sees.

```
game myIndistinguish = {
  rnd k : message;
  oracle enc (x0, x1 : message) = {
    rnd r : message;
    return encI (diff(x0, x1)) r k
  }
}.
```

The `diff` lives **inside the core's reply**:

```
encI (diff(kaf, ko)) r' (ue_key(supi1))
```

LEFT = real `K_AF` (success), RIGHT = error `ko` (failure). The oracle has the
same shape as this term, so `crypto` matches it with `x0 := kaf`, `x1 := ko`,
`r := r'`. The reply randomness `r'` is drawn **inside** the core's `try find`
branch, so every reply consumes fresh coins, as every oracle call does.

**Lemma.** `anonymity` — `equiv(frame@af_five)`, proved by
`crypto myIndistinguish`. The tactic leaves one side condition, the tautology
`SUPI <> SUPI0 => SUPI <> SUPI0` on the coins of two hypothetical replies,
closed by `constraints`. No auxiliary axioms, no admits.

### `AKMA_private_replication.sp` — replicated (multi-session) privacy

Same patch and property, but the system is replicated `!_isupi !_jaf` over
unboundedly many subscribers and AFs. Replicated sessions encrypt under
different keys (`ue_key(SUPI)`), so a single-key game cannot match them; the
game is instead the **multi-user** left-or-right formulation (Bellare,
Boldyreva, Micali, EUROCRYPT 2000), equivalent to the single-key notion up to
a hybrid over users:

```
game myIndistinguish = {
  oracle enc (i : index, x0, x1 : message) = {
    rnd r : message;
    return encI (diff(x0, x1)) r i
  }
}.
```

`encI m r i` encrypts `m` with randomness `r` under the `i`-th key; the keys
themselves disappear from the model, since nothing else uses them. One
`crypto` call closes the equivalence for every session at once, up to the same
kind of tautological residual as in the single-session file, closed by
`constraints`.

---

## Repository layout

```
.
├── AKMA.sp                        # unpatched AKMA: disproves privacy (0 admits)
├── AKMA_private.sp                # patched AKMA: single-session privacy (0 admits)
├── AKMA_private_replication.sp    # patched AKMA: multi-session privacy (0 admits)
└── README.md
```

---

## Citing / related work

- I. Boureanu, S. Wesemeyer, F. Rajaona, S. Schneider, H. Treharne.
  *A Systematic Study of Practical & Formal Privacy in the 5G AKMA Procedure.*
  IEEE EuroS&P 2025. DOI: 10.1109/EuroSP63326.2025.00010 — the symbolic
  (Tamarin) analysis these files port to the computational model.
- D. Baelde, S. Delaune, C. Jacomme, A. Koutsos, J. Lallemand.
  *The Squirrel Prover and its Logic.* ACM SIGLOG News 11(2), 2024.
- D. Baelde, A. Koutsos, J. Sauvage.
  *Foundations for Cryptographic Reductions in CCSA Logics.* CCS 2024 — the
  `crypto` / user-defined game mechanism.
- M. Bellare, A. Boldyreva, S. Micali.
  *Public-Key Encryption in a Multi-user Setting.* EUROCRYPT 2000 — the
  multi-user indistinguishability notion used in the replicated file.
- 3GPP TS 33.535 — the AKMA specification.

---

## License

No license is set yet. Add one (e.g. MIT, Apache-2.0, or CC-BY-4.0 for the proof
scripts and documentation) before publishing.
