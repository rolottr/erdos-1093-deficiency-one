module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Finset.Prod
public import Bounded.Defs

@[expose] public section

namespace Local1093
open Nat Erdos1093
def Good (k n : ℕ) := ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p

def Target : Set (ℕ × ℕ) := {x | 2*x.1 ≤ x.2 ∧ deficiency x.2 x.1 = 1 ∧ Good x.1 x.2}

def cap (k i : ℕ) := k.choose i * (k-i)

lemma good_iff {k n : ℕ} : Good k n ↔ Nat.gcd (n.descFactorial k / k.factorial) k.factorial = 1 := by
  rw [← choose_eq_descFactorial_div_factorial, ← coprime_iff_gcd_eq_one]
  constructor
  · intro h
    by_contra hn
    obtain ⟨p,hp,hd,hf⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    exact (h p hp hd).not_ge (hp.dvd_factorial.mp hf)
  · intro h p hp hd
    by_contra! hle
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hd,hp.dvd_factorial.mpr hle⟩ h

lemma cap_factorial {k i : ℕ} (hi : i < k) :
    cap k i * (i.factorial * (k-i-1).factorial) = k.factorial := by
  have he : (k-i) * (k-i-1).factorial = (k-i).factorial := by
    simpa [Nat.sub_add_cancel (show 1 ≤ k-i by omega)] using
      (Nat.factorial_succ (k-i-1)).symm
  unfold cap
  rw [show k.choose i * (k-i) * (i.factorial * (k-i-1).factorial) =
      k.choose i * i.factorial * ((k-i) * (k-i-1).factorial) by ac_rfl,
      he, choose_mul_factorial_mul_factorial hi.le]

lemma smooth_iff {k n i : ℕ} (hn : k ≤ n) (hg : Good k n) (hi : i < k) :
    n-i ∈ smoothNumbers (k+1) ↔ n-i ∣ cap k i := by
  constructor
  · intro hs
    have hc : (n-i).Coprime (n.choose k) := by
      by_contra h
      obtain ⟨p,hp,hd,hd'⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      have := mem_smoothNumbers'.mp hs p hp hd
      have := hg p hp hd'
      omega
    apply hc.dvd_of_dvd_mul_left
    unfold cap
    rw [← Nat.mul_assoc, Nat.choose_mul hi.le, Nat.mul_assoc]
    have h : (n-i).choose (k-i) * (k-i) = (n-i) * (n-i-1).choose (k-i-1) := by
      simpa [Nat.sub_add_cancel (show 1 ≤ k-i by omega),
        Nat.sub_add_cancel (show 1 ≤ n-i by omega)] using
        (Nat.add_one_mul_choose_eq (n-i-1) (k-i-1)).symm
    rw [h]
    exact dvd_mul_of_dvd_right (Nat.dvd_mul_right _ _) _
  · intro hd
    rw [mem_smoothNumbers']
    intro p hp h
    exact Nat.lt_succ_of_le (hp.dvd_factorial.mp (dvd_trans h
      (dvd_trans hd ⟨_,(cap_factorial hi).symm⟩)))

lemma smooth_factorial {k n i : ℕ} (hn : k ≤ n) (hg : Good k n) (hi : i < k) :
    n-i ∈ smoothNumbers (k+1) ↔ n-i ∣ k.factorial := by
  constructor
  · intro hs
    exact dvd_trans ((smooth_iff hn hg hi).mp hs) ⟨_,(cap_factorial hi).symm⟩
  · intro hd
    exact mem_smoothNumbers'.mpr fun p hp h =>
      Nat.lt_succ_of_le (hp.dvd_factorial.mp (dvd_trans h hd))

def test (k n : ℕ) : Bool :=
  decide (2*k ≤ n) && (Nat.gcd (n.descFactorial k / k.factorial) k.factorial == 1) &&
    (((List.range k).filter (fun i => k.factorial % (n-i) == 0)).length == 1)

lemma test_iff (k n : ℕ) : test k n = true ↔ (k,n) ∈ Target := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Target, Set.mem_ofPred_eq]
  have aux (hn : 2*k ≤ n) (hg : Good k n) :
      deficiency n k = ((List.range k).filter (fun i => k.factorial % (n-i) == 0)).length := by
    unfold deficiency
    have eq : (Finset.range k).filter (fun i => n-i ∈ smoothNumbers (k+1)) =
        (Finset.range k).filter (fun i => k.factorial % (n-i) == 0) := by
      apply Finset.filter_congr
      intro i hi
      simp only [beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero]
      exact smooth_factorial (by omega) hg (Finset.mem_range.mp hi)
    rw [eq]
    have hr : (List.range k).toFinset = Finset.range k := by ext; simp
    rw [← hr, ← List.toFinset_filter]
    exact List.toFinset_card_of_nodup (List.nodup_range.filter _)
  rw [← good_iff]
  constructor
  · rintro ⟨⟨hn,hg⟩,h⟩
    exact ⟨hn,(aux hn hg).trans h,hg⟩
  · rintro ⟨hn,h,hg⟩
    exact ⟨⟨hn,hg⟩,(aux hn hg).symm.trans h⟩

end Local1093

namespace Local1093
open Nat

theorem noCarry {k n p e : ℕ} (h : Good k n) (hn : k ≤ n)
    (hp : p.Prime) (hle : p ≤ k) (he : 0 < e) :
    k % (p^e) + (n-k) % (p^e) < p^e := by
  have ha := Nat.factorization_eq_zero_of_not_dvd
    (show ¬ p ∣ n.choose k from fun hd => (h p hp hd).not_ge hle)
  rw [Nat.factorization_choose hp hn (show Nat.log p n < Nat.log p n + e + 1 by omega),
      Finset.card_eq_zero] at ha
  by_contra! hbad
  have hmem : e ∈ (Finset.Ico 1 (Nat.log p n + e + 1)).filter
      (fun j => p ^ j ≤ k % p ^ j + (n-k) % p ^ j) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩,hbad⟩
  rw [ha] at hmem
  simp at hmem

theorem exponentCut {k n p e i : ℕ} (h : Good k n) (hn : k ≤ n) (hi : i < k)
    (hp : p.Prime) (hle : p ≤ k) (he : 0 < e) (hd : p^e ∣ n-i) :
    k % (p^e) ≤ i % (p^e) := by
  have ha := noCarry h hn hp hle he
  have hi' : i % (p^e) = n % (p^e) := (Nat.modEq_iff_dvd' (show i ≤ n by omega)).mpr hd
  have hb : n % (p^e) = k % (p^e) + (n-k) % (p^e) := by
    calc
      _ = (k + (n-k)) % (p^e) := by rw [Nat.add_sub_of_le hn]
      _ = _ := Nat.add_mod_of_add_mod_lt ha
  rw [hi', hb]
  exact Nat.le_add_right _ _

structure Cut where
  p : ℕ
  e : ℕ
  inv : ℕ

def Cut.q (c : Cut) := c.p ^ c.e
def Cut.valid (k : ℕ) (c : Cut) : Bool :=
  decide (c.p.Prime ∧ c.p ≤ k ∧ 0 < c.e)

def nextBase (a d q inv j : ℕ) :=
  a + d * ((inv * (j + q - a%q)) % q)

lemma liftResidue {a d q inv t x : ℕ} (hx : x = a + d*t) (hq : 0 < q)
    (hu : inv*d % q = 1%q) :
    x = nextBase a d q inv (x%q) + (d*q)*(t/q) := by
  have hm : x%q + q - a%q ≡ d*t [MOD q] := by
    apply Nat.ModEq.add_left_cancel (Nat.mod_modEq a q)
    rw [Nat.add_sub_of_le (by have := Nat.mod_lt a hq; omega), ← hx]
    exact Nat.add_modulus_modEq_iff.mpr (Nat.mod_modEq x q)
  have he : inv * (x%q + q - a%q) ≡ t [MOD q] := by
    apply (hm.mul_left inv).trans
    rw [← Nat.mul_assoc]
    simpa only [one_mul] using (Nat.ModEq.mul_right t (show inv*d ≡ 1 [MOD q] from hu))
  unfold nextBase
  rw [show inv * (x%q + q - a%q) % q = t%q from he, Nat.mul_assoc d q,
    Nat.add_assoc, ← Nat.mul_add, Nat.mod_add_div, ← hx]

def sieve (k B : ℕ) (last : List Cut) : List Cut → ℕ → ℕ → Bool
  | [], a, d => decide (B < a+d) &&
      (decide (a < k) || decide (B < a) ||
        last.any (fun c => c.valid k && decide (c.q ≤ k % c.q + a % c.q)))
  | c::cs, a, d =>
      c.valid k && decide (0 < c.q) && (c.inv*d % c.q == 1%c.q) &&
       (List.range (c.q - k%c.q)).all (fun j =>
         sieve k B last cs (nextBase a d c.q c.inv j) (d*c.q))

theorem sieve_sound {k n B : ℕ} (h : Good k n) (hn : 2*k ≤ n) (hb : n-k ≤ B)
    (last cs : List Cut) {a d t : ℕ} (hx : n-k = a + d*t) :
    sieve k B last cs a d = true → False := by
  induction cs generalizing a d t with
  | nil =>
    simp only [sieve, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
      Cut.valid]
    rintro ⟨hl, hh⟩
    have ht : n-k = a := by
      cases t with
      | zero => simpa using hx
      | succ t => rw [Nat.mul_succ] at hx; omega
    rcases hh with (h' | h') | ⟨c,_,⟨hp,hle,he⟩,h'⟩
    · omega
    · omega
    · exact (noCarry h (by omega) hp hle he).not_ge (ht.symm ▸ h' : c.q ≤ k%c.q + (n-k)%c.q)
  | cons c cs ih =>
    simp only [sieve, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      List.all_eq_true, List.mem_range, Cut.valid]
    rintro ⟨⟨⟨⟨hp,hle,he⟩,hq⟩,hu⟩,hall⟩
    have hj : (n-k)%c.q < c.q - k%c.q := by
      have hh : k%c.q + (n-k)%c.q < c.q := noCarry h (by omega) hp hle he
      omega
    exact ih (liftResidue hx hq hu) (hall _ hj)

def clear (k B : ℕ) (cs last : List Cut) := sieve k B last cs 0 1

theorem cleared {k B : ℕ} {cs last : List Cut} (he : clear k B cs last = true)
    {n : ℕ} (hn : 2*k ≤ n) (hg : Good k n) : B < n-k := by
  by_contra! hb
  exact sieve_sound hg hn hb last cs (a := 0) (d := 1) (t := n-k) (by simp) he

end Local1093
/-
Copyright the contributors of this file.
Licensed under the Apache License, Version 2.0 (see NOTICE).
Adapted from the upstream bridge template for a restricted result.
-/

open Nat Erdos1093
namespace Local1093

def Candidate (k i m : ℕ) : Prop :=
  i < k ∧ m ∣ cap k i ∧
    (∀ p e : ℕ, p.Prime → p ≤ k → 0 < e → p^e ∣ m → k % (p^e) ≤ i % (p^e))

theorem reduction (k n : ℕ) : (k,n) ∈ Target ↔
    ∃ i m, Candidate k i m ∧ n = m+i ∧ test k (m+i) = true := by
  constructor
  · intro ht
    obtain ⟨hn,hd,hg⟩ := ht
    change 2*k ≤ n at hn
    change deficiency n k = 1 at hd
    change Good k n at hg
    unfold deficiency at hd
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (by rw [hd]; decide : 0 < (Finset.filter
      (fun i => n-i ∈ smoothNumbers (k+1)) (Finset.range k)).card)
    obtain ⟨hir,hs⟩ := Finset.mem_filter.mp hi
    have hil := Finset.mem_range.mp hir
    have hn' : k ≤ n := by omega
    refine ⟨i, n-i, ⟨hil,(smooth_iff hn' hg hil).mp hs,
      fun p e hp hle he => exponentCut hg hn' hil hp hle he⟩, by omega, ?_⟩
    rw [Nat.sub_add_cancel (by omega : i ≤ n), test_iff]
    exact ⟨hn,hd,hg⟩
  · rintro ⟨i,m,_,rfl,h⟩
    exact (test_iff _ _).mp h

lemma bounded_n {k n : ℕ} (ht : (k,n) ∈ Target) : n ≤ k.factorial + k := by
  obtain ⟨i,m,⟨hi,hd,_⟩,rfl,_⟩ := (reduction k n).mp ht
  have hm : m ∣ k.factorial := dvd_trans hd ⟨_,(cap_factorial hi).symm⟩
  exact Nat.add_le_add (Nat.le_of_dvd (Nat.factorial_pos _) hm) hi.le

def Family := ∀ b : ℕ, ∃ k i m, b < k ∧ Candidate k i m ∧ test k (m+i) = true

theorem transfer_thm :
    {x : ℕ × ℕ | let k := x.1; let n := x.2; 2 * k ≤ n ∧ deficiency n k = 1 ∧
      ∀ p, p.Prime → (p ∣ choose n k) → k < p}.Infinite ↔ Family := by
  change Target.Infinite ↔ Family
  constructor
  · intro ht b
    obtain ⟨⟨k,n⟩,hx,he⟩ := ht.exists_notMem_finset
      ((Finset.range (b+1)).product (Finset.range (b.factorial + b + 1)))
    have hb : b < k := by
      by_contra! h
      have hh := (bounded_n hx).trans (Nat.add_le_add (Nat.factorial_le h) h)
      exact he (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩)
    obtain ⟨i,m,hc,_,hy⟩ := (reduction k n).mp hx
    exact ⟨k,i,m,hb,hc,hy⟩
  · intro h hf
    obtain ⟨b,hb⟩ := (hf.image Prod.fst).bddAbove
    obtain ⟨k,i,m,hk,_,hy⟩ := h b
    have hh : k ≤ b := hb (show k ∈ Prod.fst '' Target from
      ⟨(k,m+i),(test_iff k (m+i)).mp hy,rfl⟩)
    exact hk.not_ge hh

end Local1093
namespace Local1093
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
theorem examples_thm :
    (3,7) ∈ Target ∧ (0,0) ∉ Target ∧ (1,2) ∉ Target ∧
    (3,6) ∉ Target ∧ (8,44) ∉ Target := by
  simp only [← test_iff]
  decide +kernel

theorem pair190_thm :
    (190,6617519208464295037527782616318420102084094) ∈ Target ∧
    (190,6617519208464295037527782616318420102084095) ∈ Target := by
  simp only [← test_iff]
  decide +kernel
end Local1093

end
