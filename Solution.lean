module

public import Bounded

/-!
# Solution: Erdős Problem #1093 — deficiency-one binomial coefficients

Proves the six theorems stated in `Challenge.lean`. Each proof applies a backing theorem of the
project to its arguments: `transfer_thm`, `pair190_thm` and `examples_thm` (`Bounded/Core.lean`) and
`bounded_thm`, `exclusion_thm` and `excludedPositions_thm` (`Bounded/Range.lean`), over the
definitions `deficiency` (`Bounded/Defs.lean`) and `Good`, `Target`, `cap`, `test`, `Candidate` and
`Family` (`Bounded/Core.lean`). The statements are the same as in `Challenge.lean`, in the same `open`
contexts, and the definitions they mention are those of the files whose text `Challenge.lean` copies.
There is no `sorry`, `admit` or `native_decide` in this file or in anything it imports, and the six
theorems depend only on `propext`, `Classical.choice` and `Quot.sound` (`gate/lean_gate.py` checks
this out of band).
-/

@[expose] public section

namespace Local1093

section Core

open Nat Erdos1093

/-- Proved from `transfer_thm` (`Bounded/Core.lean`); the statement is that of `Challenge.lean`. -/
theorem transfer :
    {x : ℕ × ℕ | let k := x.1; let n := x.2; 2 * k ≤ n ∧ deficiency n k = 1 ∧
      ∀ p, p.Prime → (p ∣ choose n k) → k < p}.Infinite ↔ Family :=
  transfer_thm

/-- Proved from `pair190_thm` (`Bounded/Core.lean`); the statement is that of `Challenge.lean`. -/
theorem pair190 :
    (190,6617519208464295037527782616318420102084094) ∈ Target ∧
    (190,6617519208464295037527782616318420102084095) ∈ Target :=
  pair190_thm

/-- Proved from `examples_thm` (`Bounded/Core.lean`); the statement is that of `Challenge.lean`. -/
theorem examples :
    (3,7) ∈ Target ∧ (0,0) ∉ Target ∧ (1,2) ∉ Target ∧
    (3,6) ∉ Target ∧ (8,44) ∉ Target :=
  examples_thm

end Core

section Range

/-- Proved from `bounded_thm` (`Bounded/Range.lean`); the statement is that of `Challenge.lean`. -/
theorem bounded {k n : ℕ} (lo : 201 ≤ k) (hi : k ≤ 220) (h : 2*k ≤ n) (g : Good k n) : 1000000000 < n-k :=
  bounded_thm lo hi h g

/-- Proved from `exclusion_thm` (`Bounded/Range.lean`); the statement is that of `Challenge.lean`. -/
theorem exclusion {k n : ℕ} (lo : 201 ≤ k) (hi : k ≤ 220) (hb : n ≤ k + 1000000000) :
    (k,n) ∉ Target :=
  exclusion_thm lo hi hb

/-- Proved from `excludedPositions_thm` (`Bounded/Range.lean`); the statement is that of `Challenge.lean`. -/
theorem excludedPositions {k n i : ℕ} (lo : 201 ≤ k) (hi : k ≤ 220)
    (hn : 2*k ≤ n) (hg : Good k n) (hi' : i < k) (hc : cap k i ≤ 1000000000) :
    n-i ∉ Nat.smoothNumbers (k+1) :=
  excludedPositions_thm lo hi hn hg hi' hc

end Range

end Local1093

end
