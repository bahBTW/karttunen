import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-!
# Karttunen's Divisor-Sum Conjectures: Definitions and Reduction

Faithful OEIS definitions (`rad`, `mPart`, `leastNonDivPrime`, `sigmaStar`, `sigmaSqfree`,
`A401714`, `A401715`, `inA363082`, `inA389216`), multiplicative product formulas,
the reduction lemma to `m * primorial k`, and the prime-factor ordering lemma.
-/

namespace Karttunen

open scoped BigOperators

/-! ## 1. Faithful OEIS Definitions -/

/-- Radical (squarefree kernel) of `n`: `A007947(n)`. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- `mPart n = n / rad n`: `A003557(n)`. -/
def mPart (n : ℕ) : ℕ := n / rad n

/-- Every positive integer has a prime not dividing it. -/
theorem exists_prime_not_dvd (n : ℕ) (hn : 0 < n) : ∃ p, Nat.Prime p ∧ ¬ p ∣ n := by
  obtain ⟨p, _, hp⟩ := Nat.exists_infinite_primes (n + 1)
  refine ⟨p, hp, fun hdvd => ?_⟩
  have hle := Nat.le_of_dvd hn hdvd
  omega

/-- Least prime not dividing `n`: `A053669(n)`. -/
noncomputable def leastNonDivPrime (n : ℕ) : ℕ :=
  if h : 0 < n then Nat.find (exists_prime_not_dvd n h) else 2

/-- Sum of unitary divisors of `n`: `A034448(n)`. -/
def sigmaStar (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)), d

/-- Sum of squarefree divisors of `n`: `A048250(n)`. -/
def sigmaSqfree (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors.filter Squarefree, d

/-- OEIS `A401714(n)`. -/
noncomputable def A401714 (n : ℕ) : ℕ :=
  if mPart n < leastNonDivPrime n then 1 else 0

/-- OEIS `A401715(n)`. -/
def A401715 (n : ℕ) : ℕ :=
  if 2 * n ≤ sigmaStar n + sigmaSqfree n then 1 else 0

/-- Membership predicate for OEIS `A363082`. -/
noncomputable def inA363082 (n : ℕ) : Prop :=
  0 < n ∧ ¬ Squarefree n ∧ ¬ IsPrimePow n ∧ n < leastNonDivPrime n * rad n

/-- Membership predicate for OEIS `A389216`. -/
def inA389216 (n : ℕ) : Prop :=
  0 < n ∧ ¬ Squarefree n ∧ 2 * n ≤ sigmaStar n + sigmaSqfree n

/-- The `i`-th prime (`0`-indexed: `nthPrime 0 = 2`). -/
noncomputable def nthPrime (i : ℕ) : ℕ := Nat.nth Nat.Prime i

/-- Primorial of the first `k` primes (`primorial 0 = 1`). -/
noncomputable def primorial (k : ℕ) : ℕ := ∏ i ∈ Finset.range k, nthPrime i

/-- Product `P k = ∏_{i < k} (1 + 1 / p_{i+1})`. -/
noncomputable def P (k : ℕ) : ℚ :=
  ∏ i ∈ Finset.range k, (1 + (1 : ℚ) / (nthPrime i : ℚ))

/-! ## 2. Basic Properties of `rad`, `mPart`, `leastNonDivPrime`, `nthPrime`, `primorial`, `P` -/

private theorem prime_dvd_finset_prod_iff {ι : Type*}
    {p : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℕ) :
    p ∣ ∏ x ∈ s, f x ↔ ∃ x ∈ s, p ∣ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | @insert a s has ih =>
    rw [Finset.prod_insert has, hp.dvd_mul, ih]
    simp

private theorem factorization_prod_primes (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (p : ℕ) :
    (∏ q ∈ S, q).factorization p = if p ∈ S then 1 else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have ha : a.Prime := hS a (Finset.mem_insert_self a s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hprod_ne : (∏ q ∈ s, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hs q hq).ne_zero
    rw [Finset.prod_insert has, Nat.factorization_mul ha.ne_zero hprod_ne]
    simp only [Finsupp.coe_add, Pi.add_apply, ih hs, ha.factorization, Finsupp.single_apply]
    by_cases hpa : a = p
    · subst hpa
      simp [has]
    · simp [hpa, Ne.symm hpa]

theorem rad_pos (n : ℕ) : 0 < rad n := by
  unfold rad
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

theorem rad_ne_zero (n : ℕ) : rad n ≠ 0 := (rad_pos n).ne'

theorem rad_dvd (n : ℕ) : rad n ∣ n :=
  Nat.prod_primeFactors_dvd n

theorem mPart_mul_rad (n : ℕ) : mPart n * rad n = n :=
  Nat.div_mul_cancel (rad_dvd n)

theorem rad_mul_mPart (n : ℕ) : rad n * mPart n = n := by
  rw [mul_comm, mPart_mul_rad]

theorem mPart_pos {n : ℕ} (hn : 0 < n) : 0 < mPart n := by
  by_contra h
  have hm : mPart n = 0 := by omega
  have hzero := mPart_mul_rad n
  rw [hm, zero_mul] at hzero
  omega

theorem rad_factorization {n : ℕ} (_hn : n ≠ 0) (p : ℕ) :
    (rad n).factorization p = if p ∈ n.primeFactors then 1 else 0 := by
  unfold rad
  exact factorization_prod_primes n.primeFactors (fun q hq => Nat.prime_of_mem_primeFactors hq) p

theorem mPart_factorization {n : ℕ} (hn : n ≠ 0) (p : ℕ) :
    (mPart n).factorization p = n.factorization p - 1 := by
  have hm : mPart n ≠ 0 := (mPart_pos (Nat.pos_of_ne_zero hn)).ne'
  have hr : rad n ≠ 0 := rad_ne_zero n
  have hsum : (mPart n).factorization p + (rad n).factorization p = n.factorization p := by
    have hmul := Nat.factorization_mul hm hr
    rw [mPart_mul_rad] at hmul
    exact (congr_fun (congr_arg DFunLike.coe hmul) p).symm
  rw [rad_factorization hn] at hsum
  split_ifs at hsum with hp
  · omega
  · have hzero : n.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hp)
    omega

theorem dvd_mPart_iff_two_le_factorization {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    p ∣ mPart n ↔ 2 ≤ n.factorization p := by
  have hm : mPart n ≠ 0 := (mPart_pos (Nat.pos_of_ne_zero hn)).ne'
  rw [hp.dvd_iff_one_le_factorization hm, mPart_factorization hn p]
  omega

theorem leastNonDivPrime_prime {n : ℕ} (hn : 0 < n) : (leastNonDivPrime n).Prime := by
  dsimp only [leastNonDivPrime]
  split_ifs
  exact (Nat.find_spec (exists_prime_not_dvd n hn)).1

theorem not_leastNonDivPrime_dvd {n : ℕ} (hn : 0 < n) : ¬ leastNonDivPrime n ∣ n := by
  dsimp only [leastNonDivPrime]
  split_ifs
  exact (Nat.find_spec (exists_prime_not_dvd n hn)).2

theorem dvd_of_prime_lt_leastNonDivPrime {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hlt : p < leastNonDivPrime n) : p ∣ n := by
  dsimp only [leastNonDivPrime] at hlt
  split_ifs at hlt
  by_contra hndvd
  exact Nat.find_min (exists_prime_not_dvd n hn) hlt ⟨hp, hndvd⟩

theorem leastNonDivPrime_eq_of_lt_dvd_iff {n q : ℕ} (hn : 0 < n) (hq : q.Prime)
    (hnot : ¬ q ∣ n) (hdvd : ∀ p, p.Prime → p < q → p ∣ n) :
    leastNonDivPrime n = q := by
  have h1 : leastNonDivPrime n ≤ q := by
    dsimp only [leastNonDivPrime]
    split_ifs
    exact Nat.find_min' (exists_prime_not_dvd n hn) ⟨hq, hnot⟩
  have h2 : ¬ leastNonDivPrime n < q := by
    intro hlt
    exact (not_leastNonDivPrime_dvd hn) (hdvd _ (leastNonDivPrime_prime hn) hlt)
  omega

theorem nthPrime_prime (i : ℕ) : (nthPrime i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

theorem nthPrime_pos (i : ℕ) : 0 < nthPrime i :=
  (nthPrime_prime i).pos

theorem nthPrime_strictMono : StrictMono nthPrime :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

theorem nthPrime_inj : Function.Injective nthPrime :=
  nthPrime_strictMono.injective

theorem nthPrime_lt_nthPrime {a b : ℕ} : nthPrime a < nthPrime b ↔ a < b :=
  Nat.nth_lt_nth Nat.infinite_setOfPred_prime

theorem nthPrime_le_nthPrime {a b : ℕ} : nthPrime a ≤ nthPrime b ↔ a ≤ b :=
  nthPrime_strictMono.le_iff_le

theorem lt_nthPrime_iff_count_lt {k p : ℕ} :
    k < Nat.count Nat.Prime p ↔ nthPrime k < p :=
  Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime

theorem nthPrime_count {p : ℕ} (hp : p.Prime) : nthPrime (Nat.count Nat.Prime p) = p :=
  Nat.nth_count hp

theorem count_nthPrime (k : ℕ) : Nat.count Nat.Prime (nthPrime k) = k :=
  Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime k

theorem exists_nthPrime_lt_of_prime_lt {p k : ℕ} (hp : p.Prime) (hlt : p < nthPrime k) :
    ∃ i < k, nthPrime i = p := by
  refine ⟨Nat.count Nat.Prime p, ?_, nthPrime_count hp⟩
  rw [← nthPrime_lt_nthPrime, nthPrime_count hp]
  exact hlt

theorem primorial_pos (k : ℕ) : 0 < primorial k := by
  unfold primorial
  exact Finset.prod_pos fun i _ => nthPrime_pos i

theorem primorial_ne_zero (k : ℕ) : primorial k ≠ 0 :=
  (primorial_pos k).ne'

theorem primorial_succ (k : ℕ) : primorial (k + 1) = primorial k * nthPrime k := by
  unfold primorial
  rw [Finset.prod_range_succ]

theorem P_pos (k : ℕ) : 0 < P k := by
  unfold P
  refine Finset.prod_pos fun i _ => ?_
  have hi : (0 : ℚ) < nthPrime i := Nat.cast_pos.mpr (nthPrime_pos i)
  positivity

theorem P_succ (k : ℕ) : P (k + 1) = P k * (1 + (1 : ℚ) / (nthPrime k : ℚ)) := by
  unfold P
  rw [Finset.prod_range_succ]

theorem P_mono {a b : ℕ} (hab : a ≤ b) : P a ≤ P b := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [P_succ]
    refine le_trans ih ?_
    refine le_mul_of_one_le_right (P_pos m).le ?_
    have hm : (0 : ℚ) < nthPrime m := Nat.cast_pos.mpr (nthPrime_pos m)
    exact le_add_of_nonneg_right (by positivity)

theorem primorial_squarefree (k : ℕ) : Squarefree (primorial k) := by
  induction k with
  | zero =>
    unfold primorial
    simp
  | succ k ih =>
    rw [primorial_succ, Nat.squarefree_mul ?_]
    · exact ⟨ih, (nthPrime_prime k).squarefree⟩
    · rw [Nat.coprime_comm]
      refine (nthPrime_prime k).coprime_iff_not_dvd.mpr fun hdvd => ?_
      rw [primorial, prime_dvd_finset_prod_iff (nthPrime_prime k)] at hdvd
      rcases hdvd with ⟨i, hi, hidvd⟩
      have heq := (Nat.prime_dvd_prime_iff_eq (nthPrime_prime k) (nthPrime_prime i)).mp hidvd
      have hi_lt : i < k := Finset.mem_range.mp hi
      have hlt := nthPrime_strictMono hi_lt
      omega

theorem primorial_primeFactors (k : ℕ) :
    (primorial k).primeFactors = (Finset.range k).image nthPrime := by
  ext p
  simp only [Nat.mem_primeFactors, primorial_ne_zero, ne_eq, not_false_eq_true, and_true,
    Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨hp, hdvd⟩
    unfold primorial at hdvd
    rw [prime_dvd_finset_prod_iff hp] at hdvd
    obtain ⟨i, hi, hidvd⟩ := hdvd
    have heq := (Nat.prime_dvd_prime_iff_eq hp (nthPrime_prime i)).mp hidvd
    exact ⟨i, Finset.mem_range.mp hi, heq.symm⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨nthPrime_prime i, ?_⟩
    unfold primorial
    exact Finset.dvd_prod_of_mem nthPrime (Finset.mem_range.mpr hi)

theorem primorial_factorization (k : ℕ) (p : ℕ) :
    (primorial k).factorization p = if p ∈ (Finset.range k).image nthPrime then 1 else 0 := by
  split_ifs with hp
  · have hmem : p ∈ (primorial k).primeFactors := by rwa [primorial_primeFactors]
    exact Nat.factorization_eq_one_of_squarefree (primorial_squarefree k)
      (Nat.prime_of_mem_primeFactors hmem) ((Nat.mem_primeFactors.mp hmem).2.1)
  · rw [← primorial_primeFactors] at hp
    exact Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hp)

/-! ## 3. Multiplicative Product Formulas for `sigmaStar` and `sigmaSqfree` -/

private theorem gcd_mul_right_eq_of_coprime {d₁ d₂ a : ℕ} (hd₁ : d₁ ∣ a) (hc : d₂.Coprime a) :
    (d₁ * d₂).gcd a = d₁ := by
  refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd (dvd_mul_right d₁ d₂) hd₁)
  have h1 : (d₁ * d₂).gcd a ∣ d₁ * d₂ := Nat.gcd_dvd_left _ _
  have h2 : (d₁ * d₂).gcd a ∣ a := Nat.gcd_dvd_right _ _
  have hcop : ((d₁ * d₂).gcd a).Coprime d₂ := hc.symm.coprime_dvd_left h2
  exact hcop.dvd_of_dvd_mul_right h1

private theorem gcd_mul_left_eq_of_coprime {d₁ d₂ b : ℕ} (hd₂ : d₂ ∣ b) (hc : d₁.Coprime b) :
    (d₁ * d₂).gcd b = d₂ := by
  rw [mul_comm d₁ d₂]
  exact gcd_mul_right_eq_of_coprime hd₂ hc

private theorem coprime_mul_div_iff {a b d₁ d₂ : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a.Coprime b) (hd₁ : d₁ ∣ a) (hd₂ : d₂ ∣ b) :
    Nat.Coprime (d₁ * d₂) ((a * b) / (d₁ * d₂)) ↔
      Nat.Coprime d₁ (a / d₁) ∧ Nat.Coprime d₂ (b / d₂) := by
  have hd₁0 : d₁ ≠ 0 := fun h => ha (by simpa [h] using hd₁)
  have hd₂0 : d₂ ≠ 0 := fun h => hb (by simpa [h] using hd₂)
  have hdiv : (a * b) / (d₁ * d₂) = (a / d₁) * (b / d₂) := by
    have hmul : (a / d₁) * (b / d₂) * (d₁ * d₂) = a * b := by
      calc (a / d₁) * (b / d₂) * (d₁ * d₂)
          = (d₁ * (a / d₁)) * (d₂ * (b / d₂)) := by ring
        _ = a * b := by rw [Nat.mul_div_cancel' hd₁, Nat.mul_div_cancel' hd₂]
    exact Nat.div_eq_of_eq_mul_left
      (Nat.mul_pos (Nat.pos_of_ne_zero hd₁0) (Nat.pos_of_ne_zero hd₂0)) hmul.symm
  rw [hdiv]
  have hc1b : d₁.Coprime b := hab.coprime_dvd_left hd₁
  have hc1b' : d₁.Coprime (b / d₂) := hc1b.coprime_dvd_right (Nat.div_dvd_of_dvd hd₂)
  have hc2a : d₂.Coprime a := hab.symm.coprime_dvd_left hd₂
  have hc2a' : d₂.Coprime (a / d₁) := hc2a.coprime_dvd_right (Nat.div_dvd_of_dvd hd₁)
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · exact (h.coprime_dvd_left (dvd_mul_right d₁ d₂)).coprime_dvd_right
        (dvd_mul_right (a / d₁) (b / d₂))
    · exact (h.coprime_dvd_left (dvd_mul_left d₂ d₁)).coprime_dvd_right
        (dvd_mul_left (b / d₂) (a / d₁))
  · rintro ⟨h1, h2⟩
    exact (h1.mul_right hc1b').mul_left (hc2a'.mul_right h2)

theorem sigmaStar_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a.Coprime b) :
    sigmaStar (a * b) = sigmaStar a * sigmaStar b := by
  unfold sigmaStar
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun x => x.1 * x.2) (fun d => (d.gcd a, d.gcd b)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d₁, d₂⟩ hx
    simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hx ⊢
    rcases hx with ⟨⟨⟨hd₁, _⟩, hc₁⟩, ⟨⟨hd₂, _⟩, hc₂⟩⟩
    refine ⟨⟨mul_dvd_mul hd₁ hd₂, mul_ne_zero ha hb⟩, ?_⟩
    exact (coprime_mul_div_iff ha hb hab hd₁ hd₂).mpr ⟨hc₁, hc₂⟩
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_product] at hd ⊢
    rcases hd with ⟨⟨hdvd, _⟩, hcd⟩
    have hd1 : d.gcd a ∣ a := Nat.gcd_dvd_right d a
    have hd2 : d.gcd b ∣ b := Nat.gcd_dvd_right d b
    have hmul_eq : d.gcd a * d.gcd b = d := by
      rw [← hab.gcd_mul d, Nat.gcd_eq_left hdvd]
    have hcop := (coprime_mul_div_iff ha hb hab hd1 hd2).mp (by simpa [hmul_eq] using hcd)
    exact ⟨⟨⟨hd1, ha⟩, hcop.1⟩, ⟨⟨hd2, hb⟩, hcop.2⟩⟩
  · rintro ⟨d₁, d₂⟩ hx
    simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hx
    rcases hx with ⟨⟨⟨hd₁, _⟩, _⟩, ⟨⟨hd₂, _⟩, _⟩⟩
    ext
    · exact gcd_mul_right_eq_of_coprime hd₁ (hab.symm.coprime_dvd_left hd₂)
    · exact gcd_mul_left_eq_of_coprime hd₂ (hab.coprime_dvd_left hd₁)
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    rw [← hab.gcd_mul d, Nat.gcd_eq_left hd.1.1]
  · intro x _; rfl

theorem sigmaStar_prime_pow {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    sigmaStar (p ^ e) = p ^ e + 1 := by
  unfold sigmaStar
  rw [Nat.divisors_prime_pow hp e, Finset.filter_map, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Function.comp_apply]
  have hfilter : (Finset.range (e + 1)).filter (fun x => Nat.Coprime (p ^ x) (p ^ e / p ^ x)) =
      {0, e} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hc⟩
      have hxle : x ≤ e := Nat.lt_succ_iff.mp hx
      rw [Nat.pow_div hxle hp.pos] at hc
      by_cases hx0 : x = 0
      · left; exact hx0
      · right
        by_contra hne
        have hex : 0 < e - x := by omega
        have hd1 : p ∣ p ^ x := dvd_pow_self p hx0
        have hd2 : p ∣ p ^ (e - x) := dvd_pow_self p hex.ne'
        have hdg : p ∣ (p ^ x).gcd (p ^ (e - x)) := Nat.dvd_gcd hd1 hd2
        rw [hc] at hdg
        exact hp.not_dvd_one hdg
    · rintro (rfl | hxe)
      · exact ⟨Nat.succ_pos e, by simp⟩
      · subst hxe
        exact ⟨Nat.lt_succ_self x, by simp [Nat.div_self (pow_pos hp.pos x)]⟩
  rw [hfilter, Finset.sum_pair he.ne]
  simp [add_comm]

theorem sigmaStar_one : sigmaStar 1 = 1 := by
  unfold sigmaStar
  rw [Nat.divisors_one, Finset.filter_singleton, if_pos (by simp), Finset.sum_singleton]

theorem sigmaStar_eq_prod {n : ℕ} (hn : 0 < n) :
    sigmaStar n = ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => exact absurd hn (lt_irrefl 0)
  | prime_pow p e hp =>
    rcases Nat.eq_zero_or_pos e with rfl | he
    · simp [sigmaStar_one]
    · rw [sigmaStar_prime_pow hp he, Nat.primeFactors_prime_pow he.ne' hp,
        Finset.prod_singleton, hp.factorization_pow]
      simp
  | coprime a b ha hb hab iha ihb =>
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    rw [sigmaStar_mul_of_coprime ha0 hb0 hab, iha (by omega), ihb (by omega),
      Nat.primeFactors_mul ha0 hb0, Finset.prod_union hab.disjoint_primeFactors]
    congr 1
    · refine Finset.prod_congr rfl fun p hp => ?_
      have hnb : ¬ p ∣ b := fun h =>
        Finset.disjoint_left.mp hab.disjoint_primeFactors hp
          (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, h, hb0⟩)
      have hfb : b.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnb
      rw [Nat.factorization_mul ha0 hb0, Finsupp.coe_add, Pi.add_apply, hfb, add_zero]
    · refine Finset.prod_congr rfl fun p hp => ?_
      have hna : ¬ p ∣ a := fun h =>
        Finset.disjoint_right.mp hab.disjoint_primeFactors hp
          (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, h, ha0⟩)
      have hfa : a.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hna
      rw [Nat.factorization_mul ha0 hb0, Finsupp.coe_add, Pi.add_apply, hfa, zero_add]

theorem sigmaSqfree_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a.Coprime b) :
    sigmaSqfree (a * b) = sigmaSqfree a * sigmaSqfree b := by
  unfold sigmaSqfree
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun x => x.1 * x.2) (fun d => (d.gcd a, d.gcd b)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d₁, d₂⟩ hx
    simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hx ⊢
    rcases hx with ⟨⟨⟨hd₁, _⟩, hs₁⟩, ⟨⟨hd₂, _⟩, hs₂⟩⟩
    have hc : d₁.Coprime d₂ := (hab.coprime_dvd_left hd₁).coprime_dvd_right hd₂
    exact ⟨⟨mul_dvd_mul hd₁ hd₂, mul_ne_zero ha hb⟩, (Nat.squarefree_mul hc).mpr ⟨hs₁, hs₂⟩⟩
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_product] at hd ⊢
    rcases hd with ⟨⟨hdvd, _⟩, hs⟩
    have hd1 : d.gcd a ∣ a := Nat.gcd_dvd_right d a
    have hd2 : d.gcd b ∣ b := Nat.gcd_dvd_right d b
    have hmul_eq : d.gcd a * d.gcd b = d := by
      rw [← hab.gcd_mul d, Nat.gcd_eq_left hdvd]
    have hc : (d.gcd a).Coprime (d.gcd b) := (hab.coprime_dvd_left hd1).coprime_dvd_right hd2
    have hsf := (Nat.squarefree_mul hc).mp (by simpa [hmul_eq] using hs)
    exact ⟨⟨⟨hd1, ha⟩, hsf.1⟩, ⟨⟨hd2, hb⟩, hsf.2⟩⟩
  · rintro ⟨d₁, d₂⟩ hx
    simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hx
    rcases hx with ⟨⟨⟨hd₁, _⟩, _⟩, ⟨⟨hd₂, _⟩, _⟩⟩
    ext
    · exact gcd_mul_right_eq_of_coprime hd₁ (hab.symm.coprime_dvd_left hd₂)
    · exact gcd_mul_left_eq_of_coprime hd₂ (hab.coprime_dvd_left hd₁)
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    rw [← hab.gcd_mul d, Nat.gcd_eq_left hd.1.1]
  · intro x _; rfl

theorem sigmaSqfree_prime_pow {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    sigmaSqfree (p ^ e) = p + 1 := by
  unfold sigmaSqfree
  rw [Nat.divisors_prime_pow hp e, Finset.filter_map, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Function.comp_apply]
  have hfilter : (Finset.range (e + 1)).filter (fun x => Squarefree (p ^ x)) = {0, 1} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hx⟩
      rcases x with _ | _ | k
      · left; rfl
      · right; rfl
      · exfalso
        have hsq : p * p ∣ p ^ (k + 2) := by
          rw [← pow_two]
          exact pow_dvd_pow p (by omega)
        exact hp.ne_one (Nat.isUnit_iff.mp (hx p hsq))
    · rintro (rfl | rfl)
      · exact ⟨Nat.succ_pos e, by simp⟩
      · exact ⟨Nat.succ_lt_succ he, by simpa using hp.squarefree⟩
  rw [hfilter, Finset.sum_pair zero_ne_one]
  simp [add_comm]

theorem sigmaSqfree_one : sigmaSqfree 1 = 1 := by
  unfold sigmaSqfree
  rw [Nat.divisors_one, Finset.filter_singleton, if_pos squarefree_one, Finset.sum_singleton]

theorem sigmaSqfree_eq_prod {n : ℕ} (hn : 0 < n) :
    sigmaSqfree n = ∏ p ∈ n.primeFactors, (p + 1) := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => exact absurd hn (lt_irrefl 0)
  | prime_pow p e hp =>
    rcases Nat.eq_zero_or_pos e with rfl | he
    · simp [sigmaSqfree_one]
    · rw [sigmaSqfree_prime_pow hp he, Nat.primeFactors_prime_pow he.ne' hp,
        Finset.prod_singleton]
  | coprime a b ha hb hab iha ihb =>
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    rw [sigmaSqfree_mul_of_coprime ha0 hb0 hab, iha (by omega), ihb (by omega),
      Nat.primeFactors_mul ha0 hb0, Finset.prod_union hab.disjoint_primeFactors]

theorem sigmaStar_div_eq {n : ℕ} (hn : 0 < n) :
    (sigmaStar n : ℚ) / (n : ℚ) =
      ∏ p ∈ n.primeFactors, (1 + (1 : ℚ) / ((p : ℚ) ^ n.factorization p)) := by
  have hn0 : n ≠ 0 := hn.ne'
  rw [sigmaStar_eq_prod hn]
  have hn_cast : (n : ℚ) = ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hn0
  rw [hn_cast]
  push_cast
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp_pos : (0 : ℚ) < (p : ℚ) ^ n.factorization p := by
    have : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
    positivity
  rw [add_div, div_self hp_pos.ne']

theorem sigmaSqfree_div_eq {n : ℕ} (hn : 0 < n) :
    (sigmaSqfree n : ℚ) / (n : ℚ) =
      (1 / (mPart n : ℚ)) * ∏ p ∈ n.primeFactors, (1 + (1 : ℚ) / (p : ℚ)) := by
  rw [sigmaSqfree_eq_prod hn]
  conv_lhs => rhs; rw [← mPart_mul_rad n]
  unfold rad
  push_cast
  rw [mul_comm (mPart n : ℚ), div_mul_eq_div_div, one_div, div_eq_mul_inv,
    mul_comm ((mPart n : ℚ)⁻¹)]
  congr 1
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp_pos : (0 : ℚ) < p := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
  rw [add_div, div_self hp_pos.ne']

/-! ## 4. Reduction Lemma to `n₀ = m * primorial k` -/

theorem exists_primorial_reduction {n : ℕ} (hn : 0 < n) (hlt : mPart n < leastNonDivPrime n) :
    let k := Nat.count Nat.Prime (leastNonDivPrime n)
    let m := mPart n
    let n₀ := m * primorial k
    ∃ R : ℕ, 0 < R ∧
      n = n₀ * R ∧
      n₀.Coprime R ∧
      m < nthPrime k ∧
      mPart n₀ = m ∧
      leastNonDivPrime n₀ = nthPrime k ∧
      (sigmaStar n₀ : ℚ) / n₀ ≤ (sigmaStar n : ℚ) / n ∧
      (sigmaSqfree n₀ : ℚ) / n₀ ≤ (sigmaSqfree n : ℚ) / n ∧
      (1 < R → (sigmaStar n₀ : ℚ) / n₀ < (sigmaStar n : ℚ) / n ∧
               (sigmaSqfree n₀ : ℚ) / n₀ < (sigmaSqfree n : ℚ) / n) ∧
      (R = 1 → n = n₀) := by
  intro k m n₀
  have hq : (leastNonDivPrime n).Prime := leastNonDivPrime_prime hn
  have hqk : nthPrime k = leastNonDivPrime n := nthPrime_count hq
  have hm_lt : m < nthPrime k := by rw [hqk]; exact hlt
  have hn0_ne : n ≠ 0 := hn.ne'
  let q := leastNonDivPrime n
  let S_hi := n.primeFactors.filter (fun p => q < p)
  let R := ∏ p ∈ S_hi, p
  have hR_pos : 0 < R := Finset.prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  have hR_ne : R ≠ 0 := hR_pos.ne'
  have hm_pos : 0 < m := mPart_pos hn
  have hm_ne : m ≠ 0 := hm_pos.ne'
  have hn₀_pos : 0 < n₀ := mul_pos hm_pos (primorial_pos k)
  have hn₀_ne : n₀ ≠ 0 := hn₀_pos.ne'
  have hR_primes : ∀ p ∈ S_hi, p.Prime ∧ q < p := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
  have hR_factorization : ∀ p, R.factorization p = if p ∈ S_hi then 1 else 0 :=
    factorization_prod_primes S_hi fun q hq => (hR_primes q hq).1
  have hR_sqfree : Squarefree R := by
    refine (Nat.squarefree_iff_factorization_le_one hR_ne).mpr fun p => ?_
    rw [hR_factorization p]
    split_ifs <;> omega
  -- For every prime p, check n.factorization p = (n₀ * R).factorization p
  have hn_eq : n = n₀ * R := by
    refine Nat.eq_of_factorization_eq hn0_ne (mul_ne_zero hn₀_ne hR_ne) fun p => ?_
    by_cases hp : p.Prime
    · have hfac_n₀ : n₀.factorization p = m.factorization p + (primorial k).factorization p := by
        have hmul := Nat.factorization_mul hm_ne (primorial_ne_zero k)
        exact congr_fun (congr_arg DFunLike.coe hmul) p
      have hfac_prod : (n₀ * R).factorization p = n₀.factorization p + R.factorization p := by
        have hmul := Nat.factorization_mul hn₀_ne hR_ne
        exact congr_fun (congr_arg DFunLike.coe hmul) p
      rw [hfac_prod, hfac_n₀, mPart_factorization hn0_ne p, primorial_factorization k p, hR_factorization p]
      by_cases hpdvd : p ∣ n
      · have hp_ne_q : p ≠ q := fun heq => by subst heq; exact (not_leastNonDivPrime_dvd hn) hpdvd
        rcases lt_or_gt_of_ne hp_ne_q with hlt_q | hgt_q
        · have hp_in_prim : p ∈ (Finset.range k).image nthPrime := by
            rw [Finset.mem_image]
            have hlt' : p < nthPrime k := by rwa [hqk]
            obtain ⟨i, hi, rfl⟩ := exists_nthPrime_lt_of_prime_lt hp hlt'
            exact ⟨i, Finset.mem_range.mpr hi, rfl⟩
          have hp_not_hi : p ∉ S_hi := fun h => by
            have := (Finset.mem_filter.mp h).2; omega
          rw [if_pos hp_in_prim, if_neg hp_not_hi]
          have h1 : 1 ≤ n.factorization p := (hp.dvd_iff_one_le_factorization hn0_ne).mp hpdvd
          omega
        · have hp_not_prim : p ∉ (Finset.range k).image nthPrime := by
            rw [Finset.mem_image]
            rintro ⟨i, hi, rfl⟩
            have hlt' := nthPrime_strictMono (Finset.mem_range.mp hi)
            rw [hqk] at hlt'
            omega
          have hp_in_hi : p ∈ S_hi := Finset.mem_filter.mpr
            ⟨Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hn0_ne⟩, hgt_q⟩
          have hfac_le_1 : n.factorization p ≤ 1 := by
            by_contra hge2
            have h2 : 2 ≤ n.factorization p := by omega
            have hdvd_m : p ∣ m := (dvd_mPart_iff_two_le_factorization hn0_ne hp).mpr h2
            have hle_m : p ≤ m := Nat.le_of_dvd hm_pos hdvd_m
            omega
          have h1 : 1 ≤ n.factorization p := (hp.dvd_iff_one_le_factorization hn0_ne).mp hpdvd
          have hfac1 : n.factorization p = 1 := by omega
          rw [if_neg hp_not_prim, if_pos hp_in_hi, hfac1]
      · have hfac0 : n.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpdvd
        have hp_not_prim : p ∉ (Finset.range k).image nthPrime := by
          rw [Finset.mem_image]
          rintro ⟨i, hi, rfl⟩
          have hlt' := nthPrime_strictMono (Finset.mem_range.mp hi)
          rw [hqk] at hlt'
          exact hpdvd (dvd_of_prime_lt_leastNonDivPrime hn (nthPrime_prime i) hlt')
        have hp_not_hi : p ∉ S_hi := fun h =>
          hpdvd (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1)
        rw [if_neg hp_not_prim, if_neg hp_not_hi, hfac0]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  -- Coprimality of n₀ and R
  have hcop : n₀.Coprime R := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpn0 : p ∣ n₀ := hpdvd.trans (Nat.gcd_dvd_left n₀ R)
    have hpR : p ∣ R := hpdvd.trans (Nat.gcd_dvd_right n₀ R)
    have hp_hi : p ∈ S_hi := by
      unfold R at hpR
      rw [prime_dvd_finset_prod_iff hp] at hpR
      obtain ⟨r, hr, hpr⟩ := hpR
      rwa [(Nat.prime_dvd_prime_iff_eq hp (hR_primes r hr).1).mp hpr]
    have hgt_q : q < p := (hR_primes p hp_hi).2
    rcases hp.dvd_mul.mp hpn0 with hpm | hp_prim
    · have hle : p ≤ m := Nat.le_of_dvd hm_pos hpm
      omega
    · unfold primorial at hp_prim
      rw [prime_dvd_finset_prod_iff hp] at hp_prim
      obtain ⟨i, hi, hidvd⟩ := hp_prim
      have heq := (Nat.prime_dvd_prime_iff_eq hp (nthPrime_prime i)).mp hidvd
      have hlt_k : nthPrime i < nthPrime k := nthPrime_strictMono (Finset.mem_range.mp hi)
      rw [hqk] at hlt_k
      omega
  -- Show mPart n₀ = m
  have hmPart_n₀ : mPart n₀ = m := by
    have hn₀_primes : n₀.primeFactors = (Finset.range k).image nthPrime := by
      rw [Nat.primeFactors_mul hm_ne (primorial_ne_zero k), primorial_primeFactors]
      refine Finset.union_eq_right.mpr fun p hp => ?_
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hlt_m : p ≤ m := Nat.le_of_dvd hm_pos (Nat.dvd_of_mem_primeFactors hp)
      have hlt_q : p < nthPrime k := lt_of_le_of_lt hlt_m hm_lt
      obtain ⟨i, hi, rfl⟩ := exists_nthPrime_lt_of_prime_lt hpr hlt_q
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
    have hrad_n₀ : rad n₀ = primorial k := by
      unfold rad
      rw [hn₀_primes]
      unfold primorial
      exact Finset.prod_image (fun x _ y _ h => nthPrime_inj h)
    unfold mPart
    rw [hrad_n₀]
    exact Nat.mul_div_cancel m (primorial_pos k)
  -- Show leastNonDivPrime n₀ = nthPrime k
  have hq_n₀ : leastNonDivPrime n₀ = nthPrime k := by
    rw [hqk]
    refine leastNonDivPrime_eq_of_lt_dvd_iff hn₀_pos hq ?_ ?_
    · intro hdvd
      exact (not_leastNonDivPrime_dvd hn) (hn_eq ▸ hdvd.trans (dvd_mul_right n₀ R))
    · intro p hp hplt
      obtain ⟨i, hi, rfl⟩ := exists_nthPrime_lt_of_prime_lt hp (hqk ▸ hplt)
      refine dvd_trans ?_ (dvd_mul_left (primorial k) m)
      unfold primorial
      exact Finset.dvd_prod_of_mem nthPrime (Finset.mem_range.mpr hi)
  -- Compare sigmaStar/n and sigmaSqfree/n using multiplicativity
  have hR_pos_q : (0 : ℚ) < R := Nat.cast_pos.mpr hR_pos
  have hn₀_pos_q : (0 : ℚ) < n₀ := Nat.cast_pos.mpr hn₀_pos
  have hstar_mul : (sigmaStar n : ℚ) / n =
      ((sigmaStar n₀ : ℚ) / n₀) * ((sigmaStar R : ℚ) / R) := by
    rw [hn_eq, sigmaStar_mul_of_coprime hn₀_ne hR_ne hcop]
    push_cast
    ring
  have hsf_mul : (sigmaSqfree n : ℚ) / n =
      ((sigmaSqfree n₀ : ℚ) / n₀) * ((sigmaSqfree R : ℚ) / R) := by
    rw [hn_eq, sigmaSqfree_mul_of_coprime hn₀_ne hR_ne hcop]
    push_cast
    ring
  have hR_star_ge : R ≤ sigmaStar R := by
    rw [sigmaStar_eq_prod hR_pos]
    calc R = ∏ p ∈ R.primeFactors, p ^ R.factorization p :=
          Nat.prod_primeFactors_pow_factorization hR_ne
      _ ≤ ∏ p ∈ R.primeFactors, (p ^ R.factorization p + 1) :=
          Finset.prod_le_prod fun _ _ => Nat.le_succ _
  have hR_sf_ge : R ≤ sigmaSqfree R := by
    rw [sigmaSqfree_eq_prod hR_pos]
    calc R = ∏ p ∈ R.primeFactors, p ^ R.factorization p :=
          Nat.prod_primeFactors_pow_factorization hR_ne
      _ ≤ ∏ p ∈ R.primeFactors, (p + 1) := by
          refine Finset.prod_le_prod fun p hp => ?_
          have h1 := hR_sqfree.natFactorization_le_one p
          have hpow : p ^ R.factorization p ≤ p := by
            simpa using Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos h1
          exact hpow.trans (Nat.le_succ p)
  have hR_star_q : (1 : ℚ) ≤ (sigmaStar R : ℚ) / R := by
    rw [le_div_iff₀ hR_pos_q, one_mul]
    exact Nat.cast_le.mpr hR_star_ge
  have hR_sf_q : (1 : ℚ) ≤ (sigmaSqfree R : ℚ) / R := by
    rw [le_div_iff₀ hR_pos_q, one_mul]
    exact Nat.cast_le.mpr hR_sf_ge
  have hn₀_star_nonneg : (0 : ℚ) ≤ (sigmaStar n₀ : ℚ) / n₀ := by positivity
  have hn₀_sf_nonneg : (0 : ℚ) ≤ (sigmaSqfree n₀ : ℚ) / n₀ := by positivity
  have hn₀_star_pos : (0 : ℚ) < (sigmaStar n₀ : ℚ) / n₀ := by
    have : 0 < sigmaStar n₀ := by
      rw [sigmaStar_eq_prod hn₀_pos]
      exact Finset.prod_pos fun _ _ => Nat.succ_pos _
    positivity
  have hn₀_sf_pos : (0 : ℚ) < (sigmaSqfree n₀ : ℚ) / n₀ := by
    have : 0 < sigmaSqfree n₀ := by
      rw [sigmaSqfree_eq_prod hn₀_pos]
      exact Finset.prod_pos fun _ _ => Nat.succ_pos _
    positivity
  refine ⟨R, hR_pos, hn_eq, hcop, hm_lt, hmPart_n₀, hq_n₀, ?_, ?_, ?_, ?_⟩
  · rw [hstar_mul]
    exact le_mul_of_one_le_right hn₀_star_nonneg hR_star_q
  · rw [hsf_mul]
    exact le_mul_of_one_le_right hn₀_sf_nonneg hR_sf_q
  · intro hR_gt
    have hR_star_gt : R < sigmaStar R := by
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hR_gt.ne'
      have hpf : p ∈ R.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hR_ne⟩
      have hs := Nat.prod_primeFactors_pow_factorization hR_ne
      rw [sigmaStar_eq_prod hR_pos]
      calc R = (∏ q ∈ R.primeFactors.erase p, q ^ R.factorization q) * p ^ R.factorization p := by
            conv_lhs => rw [hs, ← Finset.mul_prod_erase R.primeFactors _ hpf, mul_comm]
        _ < (∏ q ∈ R.primeFactors.erase p, (q ^ R.factorization q + 1)) * (p ^ R.factorization p + 1) := by
            refine mul_lt_mul_of_nonneg_of_pos' ?_ (Nat.lt_succ_self _) (Nat.zero_le _) ?_
            · exact Finset.prod_le_prod fun _ _ => Nat.le_succ _
            · exact Finset.prod_pos fun _ _ => Nat.succ_pos _
        _ = ∏ q ∈ R.primeFactors, (q ^ R.factorization q + 1) := by
            rw [mul_comm]
            exact Finset.mul_prod_erase R.primeFactors (fun q => q ^ R.factorization q + 1) hpf
    have hR_sf_gt : R < sigmaSqfree R := by
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hR_gt.ne'
      have hpf : p ∈ R.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hR_ne⟩
      have hs := Nat.prod_primeFactors_pow_factorization hR_ne
      have hle1 : R.factorization p ≤ 1 := hR_sqfree.natFactorization_le_one p
      have hpow_p : p ^ R.factorization p ≤ p := by
        simpa using Nat.pow_le_pow_right hp.pos hle1
      have hlt_p : p ^ R.factorization p < p + 1 := by omega
      rw [sigmaSqfree_eq_prod hR_pos]
      calc R = (∏ q ∈ R.primeFactors.erase p, q ^ R.factorization q) * p ^ R.factorization p := by
            conv_lhs => rw [hs, ← Finset.mul_prod_erase R.primeFactors _ hpf, mul_comm]
        _ < (∏ q ∈ R.primeFactors.erase p, (q + 1)) * (p + 1) := by
            refine mul_lt_mul_of_nonneg_of_pos' ?_ hlt_p (Nat.zero_le _) ?_
            · refine Finset.prod_le_prod fun q hq => ?_
              have hq1 := hR_sqfree.natFactorization_le_one q
              have hqp : q ^ R.factorization q ≤ q := by
                simpa using Nat.pow_le_pow_right
                  (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)).pos hq1
              exact hqp.trans (Nat.le_succ q)
            · exact Finset.prod_pos fun _ _ => Nat.succ_pos _
        _ = ∏ q ∈ R.primeFactors, (q + 1) := by
            rw [mul_comm]
            exact Finset.mul_prod_erase R.primeFactors (fun q => q + 1) hpf
    constructor
    · rw [hstar_mul]
      have : (1 : ℚ) < (sigmaStar R : ℚ) / R := by
        rw [lt_div_iff₀ hR_pos_q, one_mul]; exact Nat.cast_lt.mpr hR_star_gt
      exact lt_mul_of_one_lt_right hn₀_star_pos this
    · rw [hsf_mul]
      have : (1 : ℚ) < (sigmaSqfree R : ℚ) / R := by
        rw [lt_div_iff₀ hR_pos_q, one_mul]; exact Nat.cast_lt.mpr hR_sf_gt
      exact lt_mul_of_one_lt_right hn₀_sf_pos this
  · intro hR1
    rw [hn_eq, hR1, mul_one]

/-! ## 5. Prime-Factor Ordering and Structure of `n₀ = m * primorial k` -/

theorem primorial_primeFactors_of_mul {m k : ℕ} (hm0 : 0 < m) (hm_lt : m < nthPrime k) :
    (m * primorial k).primeFactors = (Finset.range k).image nthPrime := by
  rw [Nat.primeFactors_mul hm0.ne' (primorial_ne_zero k), primorial_primeFactors]
  refine Finset.union_eq_right.mpr fun p hp => ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hle : p ≤ m := Nat.le_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨i, hi, rfl⟩ := exists_nthPrime_lt_of_prime_lt hpr (lt_of_le_of_lt hle hm_lt)
  exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩

theorem mPart_of_mul_primorial {m k : ℕ} (hm0 : 0 < m) (hm_lt : m < nthPrime k) :
    mPart (m * primorial k) = m := by
  have hpf := primorial_primeFactors_of_mul hm0 hm_lt
  have hrad : rad (m * primorial k) = primorial k := by
    unfold rad
    rw [hpf]
    unfold primorial
    exact Finset.prod_image (fun x _ y _ h => nthPrime_inj h)
  unfold mPart
  rw [hrad]
  exact Nat.mul_div_cancel m (primorial_pos k)

theorem sigmaSqfree_div_primorial {m k : ℕ} (hm0 : 0 < m) (hm_lt : m < nthPrime k) :
    (sigmaSqfree (m * primorial k) : ℚ) / (m * primorial k : ℕ) = P k / m := by
  have hn₀_pos : 0 < m * primorial k := mul_pos hm0 (primorial_pos k)
  rw [sigmaSqfree_div_eq hn₀_pos, mPart_of_mul_primorial hm0 hm_lt,
    primorial_primeFactors_of_mul hm0 hm_lt]
  unfold P
  rw [Finset.prod_image (fun x _ y _ h => nthPrime_inj h)]
  ring

theorem sigmaStar_div_primorial {m k : ℕ} (hm0 : 0 < m) (hm_lt : m < nthPrime k) :
    (sigmaStar (m * primorial k) : ℚ) / (m * primorial k : ℕ) =
      ∏ i ∈ Finset.range k,
        (1 + (1 : ℚ) / ((nthPrime i : ℚ) ^ (m.factorization (nthPrime i) + 1))) := by
  have hn₀_pos : 0 < m * primorial k := mul_pos hm0 (primorial_pos k)
  rw [sigmaStar_div_eq hn₀_pos, primorial_primeFactors_of_mul hm0 hm_lt]
  rw [Finset.prod_image (fun x _ y _ h => nthPrime_inj h)]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hfac := Nat.factorization_mul hm0.ne' (primorial_ne_zero k)
  have hfi : (m * primorial k).factorization (nthPrime i) =
      m.factorization (nthPrime i) + (primorial k).factorization (nthPrime i) :=
    congr_fun (congr_arg DFunLike.coe hfac) (nthPrime i)
  have hpi : (primorial k).factorization (nthPrime i) = 1 := by
    rw [primorial_factorization, if_pos (Finset.mem_image.mpr ⟨i, hi, rfl⟩)]
  rw [hfi, hpi]

theorem nthPrime_le_orderEmb {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime)
    {j : ℕ} (hcard : T.card = j) (i : Fin j) :
    nthPrime i.val ≤ T.orderEmbOfFin hcard i := by
  let e := T.orderEmbOfFin hcard
  have he : ∀ k (hk : k < j), nthPrime k ≤ e ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [nthPrime, Nat.nth_prime_zero_eq_two]
      exact (hT (e ⟨0, hk⟩) (Finset.orderEmbOfFin_mem T hcard ⟨0, hk⟩)).two_le
    | succ k ih =>
      intro hk
      have hk' : k < j := Nat.lt_of_succ_lt hk
      have hlt_e : e ⟨k, hk'⟩ < e ⟨k + 1, hk⟩ := e.strictMono (by simp)
      have hlt_prime : nthPrime k < e ⟨k + 1, hk⟩ := lt_of_le_of_lt (ih hk') hlt_e
      have hpe : (e ⟨k + 1, hk⟩).Prime :=
        hT (e ⟨k + 1, hk⟩) (Finset.orderEmbOfFin_mem T hcard ⟨k + 1, hk⟩)
      have hcnt : k < Nat.count Nat.Prime (e ⟨k + 1, hk⟩) := by
        rw [lt_nthPrime_iff_count_lt]
        exact hlt_prime
      calc nthPrime (k + 1) ≤ nthPrime (Nat.count Nat.Prime (e ⟨k + 1, hk⟩)) :=
            nthPrime_strictMono.monotone hcnt
        _ = e ⟨k + 1, hk⟩ := nthPrime_count hpe
  exact he i.val i.isLt

theorem primorial_le_prod_of_primes {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    primorial T.card ≤ ∏ p ∈ T, p := by
  let j := T.card
  let e := T.orderEmbOfFin (rfl : T.card = j)
  unfold primorial
  rw [← Fin.prod_univ_eq_prod_range, ← Finset.prod_coe_sort T]
  have hbij : ∏ p : T, (p : ℕ) = ∏ i : Fin j, e i := by
    symm
    refine Finset.prod_bij (fun i _ => ⟨e i, Finset.orderEmbOfFin_mem T rfl i⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro a _ b _ h
      exact e.injective (congr_arg Subtype.val h)
    · intro ⟨p, hp⟩ _
      have hex : ∃ i : Fin j, e i = p := by
        have hp' : p ∈ Set.range e := by
          simpa [e, Finset.range_orderEmbOfFin] using hp
        exact hp'
      obtain ⟨i, hi⟩ := hex
      exact ⟨i, Finset.mem_univ _, Subtype.ext hi⟩
  rw [hbij]
  exact Finset.prod_le_prod fun i _ => nthPrime_le_orderEmb hT rfl i

theorem prod_one_add_inv_le_P {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    ∏ p ∈ T, (1 + (1 : ℚ) / (p : ℚ)) ≤ P T.card := by
  let j := T.card
  let e := T.orderEmbOfFin (rfl : T.card = j)
  unfold P
  rw [← Fin.prod_univ_eq_prod_range, ← Finset.prod_coe_sort T]
  have hbij : ∏ p : T, (1 + (1 : ℚ) / (p : ℕ)) = ∏ i : Fin j, (1 + (1 : ℚ) / (e i : ℕ)) := by
    symm
    refine Finset.prod_bij (fun i _ => ⟨e i, Finset.orderEmbOfFin_mem T rfl i⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro a _ b _ h
      exact e.injective (congr_arg Subtype.val h)
    · intro ⟨p, hp⟩ _
      have hp' : p ∈ Set.range e := by simpa [e, Finset.range_orderEmbOfFin] using hp
      obtain ⟨i, hi⟩ := hp'
      exact ⟨i, Finset.mem_univ _, Subtype.ext hi⟩
  rw [hbij]
  refine Finset.prod_le_prod₀ ?_ ?_
  · intro i _
    have : (0 : ℚ) < (e i : ℚ) := Nat.cast_pos.mpr (hT (e i) (Finset.orderEmbOfFin_mem T rfl i)).pos
    positivity
  · intro i _
    have hle : nthPrime i.val ≤ e i := nthPrime_le_orderEmb hT rfl i
    have hpos : (0 : ℚ) < nthPrime i.val := Nat.cast_pos.mpr (nthPrime_pos i.val)
    gcongr

theorem primorial_card_le_self {m : ℕ} (hm : 0 < m) :
    primorial m.primeFactors.card ≤ m := by
  have h1 : primorial m.primeFactors.card ≤ ∏ p ∈ m.primeFactors, p :=
    primorial_le_prod_of_primes fun p hp => Nat.prime_of_mem_primeFactors hp
  have h2 : ∏ p ∈ m.primeFactors, p ≤ m := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)
  exact h1.trans h2

theorem P_div_P_lt_sigmaStar_div {m k : ℕ} (hm0 : 0 < m) (hm_lt : m < nthPrime k)
    (hj : 1 ≤ m.primeFactors.card) :
    P k / P m.primeFactors.card < (sigmaStar (m * primorial k) : ℚ) / (m * primorial k : ℕ) := by
  have hn₀_pos : 0 < m * primorial k := mul_pos hm0 (primorial_pos k)
  let S := (m * primorial k).primeFactors
  let T := m.primeFactors
  have hTS : T ⊆ S := by
    intro p hp
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hp,
       (Nat.dvd_of_mem_primeFactors hp).trans (dvd_mul_right m (primorial k)),
       hn₀_pos.ne'⟩
  have hS_eq : S = (Finset.range k).image nthPrime := primorial_primeFactors_of_mul hm0 hm_lt
  have hP_S : P k = ∏ p ∈ S, (1 + (1 : ℚ) / (p : ℚ)) := by
    unfold P
    rw [hS_eq, Finset.prod_image (fun x _ y _ h => nthPrime_inj h)]
  have hP_split : ∏ p ∈ S, (1 + (1 : ℚ) / (p : ℚ)) =
      (∏ p ∈ S \ T, (1 + (1 : ℚ) / (p : ℚ))) * (∏ p ∈ T, (1 + (1 : ℚ) / (p : ℚ))) := by
    rw [← Finset.prod_sdiff hTS]
  have hS_diff_eq : (sigmaStar (m * primorial k) : ℚ) / (m * primorial k : ℕ) =
      (∏ p ∈ S \ T, (1 + (1 : ℚ) / (p : ℚ))) *
      (∏ p ∈ T, (1 + (1 : ℚ) / ((p : ℚ) ^ (m * primorial k).factorization p))) := by
    rw [sigmaStar_div_eq hn₀_pos]
    rw [← Finset.prod_sdiff hTS]
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Finset.mem_sdiff] at hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp.1
    have hnot_m : ¬ p ∣ m := fun hd =>
      hp.2 (Nat.mem_primeFactors.mpr ⟨hp_prime, hd, hm0.ne'⟩)
    have hfm : m.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnot_m
    have hfp : (primorial k).factorization p = 1 := by
      have hp_img : p ∈ (Finset.range k).image nthPrime := hS_eq ▸ hp.1
      rw [primorial_factorization, if_pos hp_img]
    have hfac := Nat.factorization_mul hm0.ne' (primorial_ne_zero k)
    have htot : (m * primorial k).factorization p = 1 := by
      have := congr_fun (congr_arg DFunLike.coe hfac) p
      simp only [Finsupp.coe_add, Pi.add_apply] at this
      omega
    rw [htot, pow_one]
  have hT_nonneg : ∀ p ∈ T, (0 : ℚ) < 1 + (1 : ℚ) / (p : ℚ) := fun p hp => by
    have : (0 : ℚ) < p := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
    positivity
  have hT_prod_pos : 0 < ∏ p ∈ T, (1 + (1 : ℚ) / (p : ℚ)) := Finset.prod_pos hT_nonneg
  have hSdiff_pos : 0 < ∏ p ∈ S \ T, (1 + (1 : ℚ) / (p : ℚ)) := by
    refine Finset.prod_pos fun p hp => ?_
    have : (0 : ℚ) < p := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos
    positivity
  have hT_one_lt : 1 < ∏ p ∈ T, (1 + (1 : ℚ) / ((p : ℚ) ^ (m * primorial k).factorization p)) := by
    have hT_pos : 0 < T.card := Nat.lt_of_lt_of_le Nat.zero_lt_one hj
    obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp hT_pos
    rw [← Finset.mul_prod_erase T _ hp₀]
    have hp₀_lt : (1 : ℚ) < 1 + (1 : ℚ) / ((p₀ : ℚ) ^ (m * primorial k).factorization p₀) := by
      have : (0 : ℚ) < (p₀ : ℚ) ^ (m * primorial k).factorization p₀ := by
        have : 0 < p₀ := (Nat.prime_of_mem_primeFactors hp₀).pos
        positivity
      exact lt_add_of_pos_right 1 (by positivity)
    have herase_ge : (1 : ℚ) ≤ ∏ p ∈ T.erase p₀,
        (1 + (1 : ℚ) / ((p : ℚ) ^ (m * primorial k).factorization p)) := by
      refine Finset.one_le_prod₀ fun p hp => ?_
      have : 0 < p := (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).pos
      exact le_add_of_nonneg_right (by positivity)
    nlinarith
  have hP_T_le : ∏ p ∈ T, (1 + (1 : ℚ) / (p : ℚ)) ≤ P m.primeFactors.card :=
    prod_one_add_inv_le_P fun p hp => Nat.prime_of_mem_primeFactors hp
  calc P k / P m.primeFactors.card
      ≤ P k / (∏ p ∈ T, (1 + (1 : ℚ) / (p : ℚ))) := by
        gcongr
        exact (P_pos k).le
    _ = ∏ p ∈ S \ T, (1 + (1 : ℚ) / (p : ℚ)) := by
        rw [hP_S, hP_split, mul_div_cancel_right₀ _ hT_prod_pos.ne']
    _ < (∏ p ∈ S \ T, (1 + (1 : ℚ) / (p : ℚ))) *
          (∏ p ∈ T, (1 + (1 : ℚ) / ((p : ℚ) ^ (m * primorial k).factorization p))) :=
        lt_mul_of_one_lt_right hSdiff_pos hT_one_lt
    _ = (sigmaStar (m * primorial k) : ℚ) / (m * primorial k : ℕ) := hS_diff_eq.symm

end Karttunen
