# Bounded Lean 4 Exclusions and Dual-C++ All-$n$ Enumeration for Deficiency-One Binomial Coefficients (Erdős Problem #1093)

**Version 0.2.0** (Lean and Mathlib `v4.37.0`, Lean's module system; the six headline theorems are stated in `Challenge.lean` and declared in `Solution.lean` for registry comparison). Both original conjectures of [Erdős Problem #1093](https://www.erdosproblems.com/1093) (part (i): infinitude of good binomial coefficients of deficiency $1$; part (ii): finiteness of good binomial coefficients of deficiency $> 1$) remain **open**. This repository contributes two strictly separated verified results toward part (i):

1. **Lean 4 kernel-verified (`Bounded/`):** for every $201 \le k \le 220$ and every good binomial coefficient $\binom{n}{k}$ with $n \ge 2k$, we prove $n - k > 10^9$ (`Local1093.bounded`), excluding all deficiency-one target pairs with $n \le k + 10^9$ (`Local1093.exclusion`) and excluding every $k$-smooth position $n - i$ with $(k - i)\binom{k}{i} \le 10^9$ for arbitrary $n \ge 2k$ (`Local1093.excludedPositions`). We also kernel-verify both concrete $k = 190$ deficiency-one witnesses (`Local1093.pair190`) and prove an exact transfer equivalence (`Local1093.transfer`) with the verbatim upstream `Erdos1093.erdos_1093.parts.i` proposition.
2. **Dual-C++ computer-assisted outside the Lean kernel (`search.cpp`, `recount.cpp`, `check.py`, `records.py`):** two independent C++17 all-$n$ enumerators match byte-for-byte across all $5{,}137{,}058{,}208{,}992$ pre-filter candidates for $201 \le k \le 209$, finding **zero** good binomial coefficients of positive deficiency for any $n \ge 2k$ in this range and extending the computational frontier published before 20 December 2026 ($k \le 200$) to $k \le 209$. A repository posted later the same day, `itsfinidi/erdos-1093-deficiency`, reports the same exclusion for every $1 \le k \le 240$; that is an independent claim, it has not been reproduced here, and nothing in this repository relies on it (see **Prior work**).

**Author:** Nicolas Fernando Martini (`nmartini.dev@gmail.com`)  
**Upstream definition:** `Erdos1093.deficiency` extracted verbatim from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/ecc6eb8fff91580c0a16ad135adae1d1323b2c35/FormalConjectures/ErdosProblems/1093.lean) at commit `ecc6eb8fff91580c0a16ad135adae1d1323b2c35` (identical blob to `7db2ea3b91bfbd0ab620215163e6c488bbb916d5`, SHA-256 `b18c8076b9b7f23d365be8da5023e3cfdc800512e6ecd483f73aafaa9e17a9d0`)  
**Prior work note:** Complete all-$n$ enumerations of positive-deficiency good binomial coefficients were previously established for $k \le 101$ by Erdős–Lacampagne–Selfridge (1993), extended to $k \le 160$ by `bitterlemma/erdos-1093` (Aug 2026), and extended to $k \le 200$ (including discovering the two $k = 190$ pairs and proving `smooth_term_dvd_lcm` in Lean 4) by `janjarosz05/0kwas` (Nov 2026); `arXiv:2609.25042` was withdrawn by its author in Nov 2026 (see **Prior work** below, checked 20 December 2026). No earlier claim of Lean 4 kernel-verified bounded exclusions for $201 \le k \le 220$ or an all-$n$ exclusion through $k = 209$ was found on 20 December 2026 in the sources checked. Two independent #1093 repositories appeared on GitHub later that day, after this release: `alvarocv04/erdos-1093` and `itsfinidi/erdos-1093-deficiency`, the latter reporting an exhaustive extension to $k \le 240$ (see **Prior work**, 21 December 2026).

## The problem

For integers $n \ge 2k$, a binomial coefficient $\binom{n}{k}$ is *good* if every prime divisor of $\binom{n}{k}$ strictly exceeds $k$. When $\binom{n}{k}$ is good, its *deficiency* is the number of offsets $0 \le i < k$ such that $n - i$ is $k$-smooth (all prime factors $\le k$). [Erdős Problem #1093](https://www.erdosproblems.com/1093) (Erdős–Lacampagne–Selfridge 1993) asks:

1. **Part (i):** Are there infinitely many good binomial coefficients with deficiency $1$?
2. **Part (ii):** Are there only finitely many good binomial coefficients with deficiency $> 1$?

In [`FormalConjectures/ErdosProblems/1093.lean`](https://github.com/google-deepmind/formal-conjectures/blob/ecc6eb8fff91580c0a16ad135adae1d1323b2c35/FormalConjectures/ErdosProblems/1093.lean), `deficiency` and part (i) are stated as:

```lean
noncomputable def deficiency (n k : ℕ) : ℕ :=
  #{i ∈ range k | n - i ∈ smoothNumbers (k + 1)}

theorem erdos_1093.parts.i :
    {x : ℕ × ℕ | let k := x.1; let n := x.2; 2 * k ≤ n ∧ deficiency n k = 1 ∧
      ∀ p, p.Prime → (p ∣ choose n k) → k < p}.Infinite := by
  sorry
```

## What is Lean 4 kernel-verified

All 38 declarations in `Bounded.Defs`, `Bounded.Core`, `Bounded.Range`, and `Bounded` (theorems and lemmas; the six compared ones since 0.2.0 under their `*_thm` backing names) and the six public theorems that `Solution.lean` declares from them (44 audited declarations) are compiled with Lean `v4.37.0` / Mathlib `v4.37.0`, kernel-replayed by `leanchecker`, and audited out-of-band by `gate/lean_gate.py` with zero `sorry`, zero `admit`, zero `native_decide`, and only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Since version 0.2.0 the public names `Local1093.transfer`, `Local1093.pair190`, `Local1093.examples`, `Local1093.bounded`, `Local1093.exclusion` and `Local1093.excludedPositions` are declared in `Solution.lean`, from the backing theorems `transfer_thm`, `pair190_thm` and `examples_thm` (`Bounded/Core.lean`) and `bounded_thm`, `exclusion_thm` and `excludedPositions_thm` (`Bounded/Range.lean`), with the statements unchanged. `Challenge.lean` states the same six theorems over Mathlib only, against word-for-word copies of the definitions they mention.

### 1. Bounded lower bound and exclusions for $201 \le k \le 220$ (`Bounded/Range.lean`, `Bounded/Core.lean`)

Using Legendre's / Kummer's no-carry condition (`Local1093.noCarry`) and a formally verified Chinese Remainder Theorem residue-progression sieve (`Local1093.sieve_sound`, `Local1093.cleared`), the Lean kernel verifies per-$k$ exclusion certificates `bound201` through `bound220` via `decide +kernel`, yielding:

```lean
theorem bounded {k n : ℕ} (lo : 201 ≤ k) (hi : k ≤ 220) (h : 2*k ≤ n) (g : Good k n) :
    1000000000 < n-k

theorem exclusion {k n : ℕ} (lo : 201 ≤ k) (hi : k ≤ 220) (hb : n ≤ k + 1000000000) :
    (k,n) ∉ Target

theorem excludedPositions {k n i : ℕ} (lo : 201 ≤ k) (hi : k ≤ 220)
    (hn : 2*k ≤ n) (hg : Good k n) (hi' : i < k) (hc : cap k i ≤ 1000000000) :
    n-i ∉ Nat.smoothNumbers (k+1)
```

where `cap k i := k.choose i * (k - i)` and `Target := {x | 2*x.1 ≤ x.2 ∧ deficiency x.2 x.1 = 1 ∧ Good x.1 x.2}`. Note that `excludedPositions` holds for **arbitrary** $n \ge 2k$ (no upper bound on $n$): any $k$-smooth term $n - i$ of a good $\binom{n}{k}$ must divide `cap k i` (`Local1093.smooth_iff`), so `cap k i ≤ 10^9` conflicts with `n - k > 10^9`.

The Lean file `Bounded/Range.lean` is deterministically generated by `range.py 201 220 1000000000`, while its mathematical soundness depends solely on the Lean kernel checking `sieve_sound` and `cleared` — `range.py` is untrusted certificate generation.

### 2. Concrete $k = 190$ witnesses and controls (`Bounded/Core.lean`)

Using the kernel-verified executable criterion `Local1093.test` and its exact equivalence `Local1093.test_iff`:

```lean
theorem examples :
    (3,7) ∈ Target ∧ (0,0) ∉ Target ∧ (1,2) ∉ Target ∧
    (3,6) ∉ Target ∧ (8,44) ∉ Target

theorem pair190 :
    (190,6617519208464295037527782616318420102084094) ∈ Target ∧
    (190,6617519208464295037527782616318420102084095) ∈ Target
```

### 3. Exact transfer equivalence with upstream `erdos_1093.parts.i` (`Bounded/Defs.lean`, `Bounded/Core.lean`)

`Bounded/Defs.lean` preserves `Erdos1093.deficiency` verbatim from `FormalConjectures/ErdosProblems/1093.lean`. `Bounded/Core.lean` proves `good_iff`, `cap_factorial`, `smooth_iff`, `smooth_factorial`, `noCarry`, `exponentCut`, `reduction`, `bounded_n` ($n \le k! + k$), and:

```lean
theorem transfer :
    {x : ℕ × ℕ | let k := x.1; let n := x.2; 2 * k ≤ n ∧ deficiency n k = 1 ∧
      ∀ p, p.Prime → (p ∣ choose n k) → k < p}.Infinite ↔ Family
```

where `Local1093.Family` asks for arbitrarily large $k$ admitting a divisor candidate `(k, i, m)` passing `Candidate k i m` and `test k (m + i) = true`. The left-hand side of `Local1093.transfer` matches `Erdos1093.erdos_1093.parts.i` verbatim.

## What is dual-C++ verified outside the Lean kernel

No Lean theorem executes the C++ enumerations. To test all $n \ge 2k$ (with no upper bound on $n$) for $201 \le k \le 209$, this repository includes two independent C++17 enumerators, their exact Python validator, and the complete output records:

- **`search.cpp`:** enumerates candidate smooth factors $m = A \cdot B \mid \mathrm{cap}(k, i)$ per offset $0 \le i < k$ from maximal no-carry prime-power exponents, uses AVX-512F bitmask intersection over 10 prime-power moduli up to $512$, and runs exact prime-power digit-domination checks on every surviving candidate.
- **`recount.cpp`:** independently derives prime-power bounds from the factorial ratio $k! / (i!(k - 1 - i)!)$, cuts options by counting multiples in $k$ consecutive integers, uses `std::bitset<8192>` intersection over 9 prime-power moduli up to $450$, and checks all surviving candidates by multiple-count invariants.
- **`check.py` & `records.py`:** independently recompute the exact per-$k$ candidate total in Python, run self-tests including 6 planted corruption cases, reconstruct every emitted candidate in arbitrary precision, and check $\gcd(\binom{n}{k}, k!) = 1$ and the full list of $k$-smooth offsets $0 \le i < k$.
- **`PROOF.md`:** documents the mathematical equivalence between the divisor/no-carry characterization and both C++ algorithms, including explicit 128-bit overflow bounds.

### Summary of dual-C++ enumeration results (`1-20.json`, `190-190.json`, `201-201.json`, `202-209.json`, `inputs.json`)

Both `search.cpp` and `recount.cpp` agreed byte-for-byte on every candidate count and every hit across all four intervals:

| Range | Purpose | Pre-filter candidates (both programs) | Positive-deficiency hits |
|---|---|---:|---:|
| $1 \le k \le 20$ | Validation control (also cross-checked brute-force for $n \le 5000$) | $6{,}607$ | $59$ |
| $k = 190$ | Validation control (recovers both known $k = 190$ pairs) | $464{,}629{,}951{,}376$ | $2$ |
| $k = 201$ | New all-$n$ exclusion | $437{,}873{,}347{,}640$ | $0$ |
| $202 \le k \le 209$ | New all-$n$ exclusion | $4{,}699{,}184{,}861{,}352$ | $0$ |
| **Total $201 \le k \le 209$** | **All-$n$ exclusion beyond prior $k \le 200$ frontier** | **$5{,}137{,}058{,}208{,}992$** | **$0$** |

Per-$k$ candidate totals for $201 \le k \le 209$:

| $k$ | Pre-filter candidates | Hits |
|---:|---:|---:|
| 201 | $437{,}873{,}347{,}640$ | 0 |
| 202 | $276{,}561{,}123{,}432$ | 0 |
| 203 | $229{,}819{,}668{,}392$ | 0 |
| 204 | $543{,}751{,}617{,}464$ | 0 |
| 205 | $554{,}628{,}751{,}208$ | 0 |
| 206 | $388{,}934{,}637{,}672$ | 0 |
| 207 | $475{,}230{,}641{,}116$ | 0 |
| 208 | $1{,}325{,}766{,}141{,}756$ | 0 |
| 209 | $904{,}492{,}280{,}312$ | 0 |

**Trusted base for the all-$n$ $201 \le k \le 209$ exclusion:** the mathematical exhaustiveness argument in `PROOF.md`, both C++17 implementations (`search.cpp`, `recount.cpp`), the C++ compiler (`g++` / `libstdc++`), and the x86-64 hardware that executed the binaries.

## What is not claimed

- **Infinitude remains open:** neither `erdos_1093.parts.i` (`Local1093.Family`) nor `erdos_1093.parts.ii` is proved or disproved.
- **Boundary between Lean and C++:** the Lean 4 kernel verifies $n - k > 10^9$ (and all-$n$ position exclusions for $\mathrm{cap}(k, i) \le 10^9$) for $201 \le k \le 220$, the $k = 190$ witnesses, and the exact transfer equivalence; it does **not** execute or certify the all-$n$ exclusion for $201 \le k \le 209$, which is computer-assisted via dual C++ enumeration outside the Lean kernel.
- **$k \ge 210$:** the all-$n$ search stops at $k = 209$ and does not settle any $k \ge 210$ for unbounded $n$.
- **Record check vs. fresh C++ replay:** `./verify.sh` checks the Lean 4 proofs, `range.py` regeneration, `check.py` self-tests, and record consistency (`records.py` against `inputs.json` and the JSON tables). It does not re-execute the $5.137 \times 10^{12}$-candidate C++ search; independent fresh replay is provided by `./replay.sh`.

## Evidence summary

| Result | Evidence label | Verification mechanism |
|---|---|---|
| $n - k > 10^9$ for all good $\binom{n}{k}$, $201 \le k \le 220$ (`Local1093.bounded`, `exclusion`) | Lean 4 kernel-verified | `lake build`, `leanchecker`, `gate/lean_gate.py` (44 audited declarations, standard axioms only) |
| All-$n$ position exclusion for $(k - i)\binom{k}{i} \le 10^9$, $201 \le k \le 220$ (`Local1093.excludedPositions`) | Lean 4 kernel-verified | Same |
| Concrete $k = 190$ witnesses (`Local1093.pair190`) & controls (`Local1093.examples`) | Lean 4 kernel-verified | Same |
| Exact transfer equivalence with upstream `erdos_1093.parts.i` (`Local1093.transfer`) | Lean 4 kernel-verified | Same + blind statement check against upstream `1093.lean` |
| No positive-deficiency good $\binom{n}{k}$ for any $n \ge 2k$, $201 \le k \le 209$ | Computer-assisted (dual independent C++, outside Lean kernel) | Byte-for-byte agreement of `search.cpp` and `recount.cpp` over $5{,}137{,}058{,}208{,}992$ candidates + blind proof/code audit + `check.py`/`records.py` |

## Prior work (checked 20 December 2026; GitHub and trackers looked at again on 21 December 2026)

Checked on 2026-12-20 against [erdosproblems.com/1093](https://www.erdosproblems.com/1093), [`teorth/erdosproblems`](https://github.com/teorth/erdosproblems), [`erdosproblemaday.com/problem/1093`](https://erdosproblemaday.com/problem/1093), [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1093.lean) (file and PRs/issues), GitHub repositories and code search, the Palomar Registry search API, arXiv, Zenodo, and OEIS (`A003458`). This is not a complete literature search, and we make no correctness judgments on third-party work.

- **P. Erdős, C. B. Lacampagne, and J. L. Selfridge (1993),** *Estimates of the least prime factor of a binomial coefficient*, Math. Comp. **61** (203), 215–224 ([doi:10.1090/S0025-5718-1993-1199990-6](https://doi.org/10.1090/S0025-5718-1993-1199990-6)). Introduced the deficiency of good binomial coefficients and determined all good binomial coefficients with positive deficiency for $k \le 101$ (176 entries).
- **`google-deepmind/formal-conjectures`** ([`FormalConjectures/ErdosProblems/1093.lean`](https://github.com/google-deepmind/formal-conjectures/blob/ecc6eb8fff91580c0a16ad135adae1d1323b2c35/FormalConjectures/ErdosProblems/1093.lean), PRs #1328, #1532, #4986, #6762). Formalizes `Erdos1093.deficiency` and both open parts of Erdős #1093. We extract `Erdos1093.deficiency` verbatim in `Bounded/Defs.lean` and match `erdos_1093.parts.i` verbatim on the left-hand side of `Local1093.transfer`.
- **`bitterlemma/erdos-1093`** (Aug 2026, [GitHub](https://github.com/bitterlemma/erdos-1093)). Computational enumeration extending the ELS93 complete table from $k \le 101$ to $k \le 160$, reproducing all 176 ELS93 entries and reporting 6 new deficiency-one entries for $102 \le k \le 160$.
- **`janjarosz05/0kwas`** (Nov 2026, [GitHub](https://github.com/janjarosz05/0kwas), `Kwas/Erdos1093.lean` and `reports/erdos1093/report.md`). Formalizes Lucas digit domination and `smooth_term_dvd_lcm` in Lean 4, and extends the complete all-$n$ search through $k \le 200$, reporting 9 new deficiency-one pairs for $126 \le k \le 200$ including the two consecutive $k = 190$ pairs (`Local1093.pair190` here provides a Lean 4 kernel proof of those two pairs).
- **X. Zhang (2026),** *Infinitely Many Binomial Coefficients of Deficiency One* ([arXiv:2609.25042](https://arxiv.org/abs/2609.25042)). Submitted August 2026 and withdrawn by the author on 2 November 2026 (noting an error in the no-carry condition).
- **`alvarocv04/erdos-1093`** (20 Dec 2026, 17:54 UTC, [GitHub](https://github.com/alvarocv04/erdos-1093)). Appeared on GitHub after this repository's release. Reports an exhaustive deficiency classification for $2 \le k \le 200$, all $n \ge 2k$, and a standalone Lean 4 file proving a carry bound, soundness bridges and four witnesses including the two $k = 190$ pairs; its README states that it does not import Mathlib or prove a bridge to the `Nat.choose` / `Nat.smoothNumbers` definitions of the formal-conjectures statement. Not checked by us.
- **`itsfinidi/erdos-1093-deficiency`** (20 Dec 2026, 21:00 UTC; v1.0.1 on 21 Dec 2026; [GitHub](https://github.com/itsfinidi/erdos-1093-deficiency); tracker submission [`6u635x`](https://erdosproblemaday.com/submission/6u635x), reviewed PARTIAL on 21 Dec 2026). Appeared on GitHub after this repository's release. Reports three elementary structural theorems and a "certified exhaustive extension" for $1 \le k \le 240$ with no upper bound on $n$: 155,799,358,545,308 candidates and no pair of positive deficiency for $201 \le k \le 240$, obtained by a Python meet-in-the-middle search with an independent Python verifier; it contains no Lean proof. Its range exceeds the $k \le 209$ range of the C++ enumeration in this repository. **Status here: an independent claim, not reproduced by us.** Its README credits this repository's $201 \le k \le 209$ enumeration as agreeing with its certification; the tracker's review of `6u635x` reports agreement of independent code at $k = 201$ and a rerun of that repository's own solver at $k = 202$--$206$ and $k = 222$ only.
- **OEIS [`A003458`](https://oeis.org/A003458):** Erdős–Selfridge function for least prime factors of binomial coefficients.
- **Trackers & registries:** On 2026-12-20, `teorth/erdosproblems` and `erdosproblemaday.com/problem/1093` list #1093 as OPEN; no matching entries were found in the Palomar Registry search API or Zenodo. On 2026-12-21, `erdosproblems.com/1093` showed no proof claim, `erdosproblemaday.com/problem/1093` still said OPEN, the `formal-conjectures` file on `main` was byte-identical to the pinned commit with both parts still `sorry`, and the 200 most recent registry records at `data.palomar-registry.org/recent.json` had no entry mentioning 1093.

## How to verify

### 1. Lean 4 kernel verification & record check (one command)

Requires [elan](https://github.com/leanprover/elan) (toolchain pinned in `lean-toolchain`: `leanprover/lean4:v4.37.0`, Mathlib `v4.37.0` = `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`) and Python 3:

```sh
./verify.sh
```

`verify.sh` fetches the prebuilt Mathlib cache when not already present, then runs:

1. `python3 -I -B check_statements.py`: checks that `Challenge.lean` copies `deficiency`, `Good`, `Target`, `cap`, `test`, `Candidate` and `Family` word for word from `Bounded/Defs.lean` and `Bounded/Core.lean`, and that the six statements are identical in `Challenge.lean`, `Solution.lean` and the backing `*_thm` theorems, in the same `open` contexts, with five negative controls.
2. `lake env lean Challenge.lean`: must elaborate with exactly six `declaration uses 'sorry'` warnings and no other diagnostic.
3. `lake build Bounded` and `lake build Solution`.
4. `gate/lean_gate.py` across the local modules (`Bounded`, `Bounded.Defs`, `Bounded.Core`, `Bounded.Range`, `Solution`):
   - Heuristic source scan for `sorry`, `admit`, `native_decide`, `axiom`, metaprogramming, and suspicious lakefile options.
   - `lake build` and `lake-manifest.json` pinned-revision check.
   - Full kernel replay of all 5 modules via `leanchecker`.
   - Out-of-band axiom audit via `gate/lean/GateAudit.lean` on the 38 theorems and lemmas of the proof modules and on the six public theorems of `Solution.lean` (44 named declarations in `Local1093`).
5. Deterministic regeneration check: runs `python3 -B range.py 201 220 1000000000` and verifies byte-for-byte identity with `Bounded/Range.lean`.
6. Record integrity check: runs `python3 -B -O records.py`, executing `check.py`'s self-tests (known controls plus 6 planted corruption tests) and validating both `search` and `recount` streams in `inputs.json` against `1-20.json`, `190-190.json`, `201-201.json`, and `202-209.json`.

`verify.sh`, `gate/lean_gate.py` and `check_statements.py` live inside this repository; an independent verifier can run their own copy of the audit scripts against the Lean sources, and `lake comparator --config comparator.json` against a built `Challenge` and `Solution`.

GitHub Actions CI (`.github/workflows/ci.yml`) runs `bash verify.sh` on every push and pull request. A push to `main` also runs Palomar's mechanical preflight (`.github/workflows/palomar-preflight.yml`), which is advisory and is not a registry submission.

### Registry comparison

- `Challenge.lean` states the six headline theorems with `sorry`, over Mathlib only: `Erdos1093.deficiency` and the six project definitions the statements reach (`Good`, `Target`, `cap`, `test`, `Candidate`, `Family`) are copied word for word, each in the `open` context of its source file.
- `Solution.lean` declares the public theorems from their backing `*_thm` theorems, with the statements of `Challenge.lean`.
- `comparator.json` names the six compared theorems and the permitted axioms; `formalization.yaml` is the registry metadata (formalization.yaml v0.4).

## Changes in 0.2.0

- Ported the project from Lean and Mathlib `v4.34.1` to `v4.37.0` and to Lean's module system: every Lean file starts with `module`, every import is public, and every file with declarations exports them with `@[expose] public section`; `gate/lean/GateAudit.lean` makes `main` public for `lean --run`. A normalized diff of every Mathlib name the proofs use between the two Mathlib checkouts showed no change of statement, and no proof line changed apart from the six renames below.
- The six headline theorems keep their public names, now declared in `Solution.lean`; their proofs are `transfer_thm`, `pair190_thm`, `examples_thm` (`Bounded/Core.lean`) and `bounded_thm`, `exclusion_thm`, `excludedPositions_thm` (`Bounded/Range.lean`), with the same statements as before. `range.py` emits the ported header and the three backing names.
- Added `Challenge.lean`, `Solution.lean`, `comparator.json`, a root `formalization.yaml` (replacing the `palomar/` draft), `check_statements.py` and the Palomar preflight workflow.
- `verify.sh` additionally checks the definition and statement identity between `Challenge.lean`, `Solution.lean` and the project files, elaborates `Challenge.lean` (exactly six `sorry` warnings), and runs the gate on `Solution` as well (44 audited declarations).
- Recorded two independent #1093 repositories that appeared on GitHub on 20 December 2026 after the 0.1.0 release (see **Prior work**).

### 2. Optional fresh replay of the dual-C++ all-$n$ search

To re-run both C++ enumerations from scratch and compare their fresh outputs against the published JSON tables (requires Linux on x86-64 with AVX-512F, GCC 13+, `libstdc++`, and Python 3.9+):

```sh
./replay.sh
```

## Repository layout

| Path | Description |
|---|---|
| `Bounded/Defs.lean` | Verbatim `Erdos1093.deficiency` excerpt from `google-deepmind/formal-conjectures` |
| `Bounded/Core.lean` | Exact divisor/no-carry theory, executable `test`, sound CRT `sieve`, `transfer_thm`, `examples_thm`, `pair190_thm` |
| `Bounded/Range.lean` | Kernel-verified `bound201`..`bound220`, `bounded_thm`, `exclusion_thm`, `excludedPositions_thm` (generated by `range.py`) |
| `Bounded.lean` | Root Lean module |
| `Challenge.lean` | The six headline statements with `sorry`, over Mathlib only, with word-for-word copies of `deficiency` and of the definitions the statements reach |
| `Solution.lean` | The six public theorems, declared from their `*_thm` backing theorems |
| `comparator.json`, `formalization.yaml` | Compared theorem names and permitted axioms; registry metadata (formalization.yaml v0.4) |
| `check_statements.py` | Text check of the definition and statement identity between `Challenge.lean`, `Solution.lean` and the project files |
| `PROOF.md` | Mathematical proof details for both the Lean theorems and the dual-C++ enumerators |
| `range.py` | Untrusted generator that produces `Bounded/Range.lean` |
| `search.cpp`, `recount.cpp` | Independent C++17 all-$n$ enumerators |
| `check.py`, `records.py` | Exact Python validator, self-tests, and record-table verifier |
| `inputs.json`, `1-20.json`, `190-190.json`, `201-201.json`, `202-209.json` | Complete stream records and validated summary tables |
| `verify.sh`, `replay.sh` | One-command verification script and full C++ replay script |
| `.github/workflows/` | `ci.yml` (runs `verify.sh`) and `palomar-preflight.yml` (Palomar's mechanical preflight on pushes to `main`) |
| `gate/` | Standalone Lean verification gate (`lean_gate.py`, `leanlex.py`, `lean/GateAudit.lean`) |

## AI involvement

- **Proof discovery, Lean 4 formalization, and dual C++ implementations:** Codex (`gpt-6.3-astra`).
- **Independent cross-family blind Lean statement audit:** Antigravity (Gemini) — confirmed verbatim fidelity of `Erdos1093.deficiency` and `Local1093.transfer` against upstream `FormalConjectures/ErdosProblems/1093.lean` with zero objections.
- **Independent cross-family blind proof and dual-C++ exhaustiveness review:** Antigravity (Gemini) — audited `PROOF.md`, `search.cpp`, and `recount.cpp` for completeness, overflow safety, and off-by-one correctness with no objection found.
- **Port to Lean/Mathlib `v4.37.0` and the module system, `Challenge.lean`/`Solution.lean`, registry metadata and preflight workflow:** GLM 5.4 (version 0.2.0); checked by the same mechanical gate, the textual identity check in `verify.sh` and `lake comparator`, with no separate agent statement check of these additions.
- **Human review and publication:** Nicolas Fernando Martini reviewed the results, prior-work record, and release packaging and authorized publication.

## Citation

See [`CITATION.cff`](CITATION.cff).

## License

Original code, scripts, C++ enumerators, and Lean 4 proofs in this repository are licensed under the [MIT License](LICENSE) (`Copyright (c) 2026 Nicolas Fernando Martini`).  
`Bounded/Defs.lean` and the upstream proposition in `Local1093.transfer` (`Bounded/Core.lean`) contain excerpts from `google-deepmind/formal-conjectures` licensed under the Apache License, Version 2.0 (the definition is repeated word for word in `Challenge.lean`); see [`NOTICE`](NOTICE) for full attribution.

Contact: open an issue in this repository, or email `nmartini.dev@gmail.com`.
