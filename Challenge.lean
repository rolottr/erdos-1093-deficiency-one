module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.NumberTheory.SmoothNumbers

/-!
# Challenge: Erdős Problem #1093 — deficiency-one binomial coefficients

[Erdős Problem #1093](https://www.erdosproblems.com/1093) asks whether there are infinitely many good
binomial coefficients (every prime factor larger than the lower index $k$) of deficiency $1$ (part i),
and only finitely many of deficiency greater than $1$ (part ii). In Lean the deficiency is
`Erdos1093.deficiency`, the definition of
[`FormalConjectures/ErdosProblems/1093.lean`](https://github.com/google-deepmind/formal-conjectures/blob/ecc6eb8fff91580c0a16ad135adae1d1323b2c35/FormalConjectures/ErdosProblems/1093.lean)
of google-deepmind/formal-conjectures (commit `ecc6eb8fff91580c0a16ad135adae1d1323b2c35`), copied word for word. Both parts
are open and are **not** claimed here.

This file states six results of the repository; each is left as a `sorry` here and proved in
`Solution.lean`. The definitions they mention are copied word for word from the project files
(`Bounded/Defs.lean` and `Bounded/Core.lean`), each inside the `open` context of its source file, so
that this file depends on Mathlib only.

| Declaration | Meaning |
|---|---|
| `Local1093.transfer` | the proposition of `erdos_1093.parts.i` (the set of pairs $(k, n)$ with $n \ge 2k$, `deficiency n k = 1` and no prime factor of $\binom{n}{k}$ at most $k$ is infinite) is equivalent to `Family`: there are candidates with arbitrarily large $k$ |
| `Local1093.pair190` | the two pairs with $k = 190$ and $n = 6617519208464295037527782616318420102084094$, $n = 6617519208464295037527782616318420102084095$ lie in `Target` |
| `Local1093.examples` | five small control cases: $(3, 7)$ lies in `Target`; $(0, 0)$, $(1, 2)$, $(3, 6)$ and $(8, 44)$ do not |
| `Local1093.bounded` | for $201 \le k \le 220$, $n \ge 2k$ and `Good k n`: $10^9 < n - k$ |
| `Local1093.exclusion` | for $201 \le k \le 220$ no pair $(k, n)$ with $n \le k + 10^9$ lies in `Target` |
| `Local1093.excludedPositions` | for $201 \le k \le 220$, $n \ge 2k$, `Good k n`, $i < k$ and `cap k i` at most $10^9$: the term $n - i$ is not $k$-smooth, for every $n$ |

`Target` is the set of the part (i) statement with `Good` in place of its last clause. The
infinitude of that set (`erdos_1093.parts.i`) and the finiteness asked by `erdos_1093.parts.ii` both
remain unsettled: the results here are exclusions in a bounded range, two witnesses and an
equivalence.
-/

@[expose] public section

/-! ## The upstream definition, in the `open` context of `Bounded/Defs.lean` -/

namespace Erdos1093

open Finset Nat

/--
If defined, the deficiency is the count of $0 \le i < k$ such that $n - i$ is $k$-smooth,
that is, divisible only by primes $\le k$.

`Nat.smoothNumbers m` is the set of positive naturals all of whose prime factors are
$< m$, so "$k$-smooth" in the sense above is `Nat.smoothNumbers (k + 1)`.
-/
noncomputable def deficiency (n k : ℕ) : ℕ :=
  #{i ∈ range k | n - i ∈ smoothNumbers (k + 1)}

end Erdos1093

/-! ## The definitions the statements reach, in the `open` context of `Bounded/Core.lean` -/

namespace Local1093

section Core

open Nat Erdos1093

/-- Copied word for word from `Bounded/Core.lean`. -/
def Good (k n : ℕ) := ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p

/-- Copied word for word from `Bounded/Core.lean`. -/
def Target : Set (ℕ × ℕ) := {x | 2*x.1 ≤ x.2 ∧ deficiency x.2 x.1 = 1 ∧ Good x.1 x.2}

/-- Copied word for word from `Bounded/Core.lean`. -/
def cap (k i : ℕ) := k.choose i * (k-i)

/-- Copied word for word from `Bounded/Core.lean`. -/
def test (k n : ℕ) : Bool :=
  decide (2*k ≤ n) && (Nat.gcd (n.descFactorial k / k.factorial) k.factorial == 1) &&
    (((List.range k).filter (fun i => k.factorial % (n-i) == 0)).length == 1)

/-- Copied word for word from `Bounded/Core.lean`. -/
def Candidate (k i m : ℕ) : Prop :=
  i < k ∧ m ∣ cap k i ∧
    (∀ p e : ℕ, p.Prime → p ≤ k → 0 < e → p^e ∣ m → k % (p^e) ≤ i % (p^e))

/-- Copied word for word from `Bounded/Core.lean`. -/
def Family := ∀ b : ℕ, ∃ k i m, b < k ∧ Candidate k i m ∧ test k (m+i) = true

/-! ## The statements -/

/-- The statement of `transfer_thm` (`Bounded/Core.lean`), copied word for word. -/
theorem transfer :
    {x : ℕ × ℕ | let k := x.1; let n := x.2; 2 * k ≤ n ∧ deficiency n k = 1 ∧
      ∀ p, p.Prime → (p ∣ choose n k) → k < p}.Infinite ↔ Family := by
  sorry

/-- The statement of `pair190_thm` (`Bounded/Core.lean`), copied word for word. -/
theorem pair190 :
    (190,6617519208464295037527782616318420102084094) ∈ Target ∧
    (190,6617519208464295037527782616318420102084095) ∈ Target := by
  sorry

/-- The statement of `examples_thm` (`Bounded/Core.lean`), copied word for word. -/
theorem examples :
    (3,7) ∈ Target ∧ (0,0) ∉ Target ∧ (1,2) ∉ Target ∧
    (3,6) ∉ Target ∧ (8,44) ∉ Target := by
  sorry

end Core

section Range

/-- The statement of `bounded_thm` (`Bounded/Range.lean`), copied word for word. -/
theorem bounded {k n : ℕ} (lo : 201 ≤ k) (hi : k ≤ 220) (h : 2*k ≤ n) (g : Good k n) : 1000000000 < n-k := by
  sorry

/-- The statement of `exclusion_thm` (`Bounded/Range.lean`), copied word for word. -/
theorem exclusion {k n : ℕ} (lo : 201 ≤ k) (hi : k ≤ 220) (hb : n ≤ k + 1000000000) :
    (k,n) ∉ Target := by
  sorry

/-- The statement of `excludedPositions_thm` (`Bounded/Range.lean`), copied word for word. -/
theorem excludedPositions {k n i : ℕ} (lo : 201 ≤ k) (hi : k ≤ 220)
    (hn : 2*k ≤ n) (hg : Good k n) (hi' : i < k) (hc : cap k i ≤ 1000000000) :
    n-i ∉ Nat.smoothNumbers (k+1) := by
  sorry

end Range

end Local1093

end
