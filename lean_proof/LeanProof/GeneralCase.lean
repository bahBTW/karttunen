import LeanProof.Defs

/-!
# Karttunen's Divisor-Sum Conjectures: Purely Rational Proof for `j ≥ 7`

Establishes `2 < sigmaStar (m * primorial k) / (m * primorial k)` whenever `m < nthPrime k`
and `m` has `j ≥ 7` distinct prime factors, using purely rational arithmetic (`ℚ` and `ℕ`)
with no logarithms or infinite series.
-/

namespace Karttunen

open scoped BigOperators

/-! ## 1. Finite Sum of Reciprocal Squares -/

theorem sum_inv_sq_le (N : ℕ) (hN : 3 ≤ N) :
    ∑ b ∈ Finset.Icc 1 N, (1 : ℚ) / (b : ℚ) ^ 2 ≤ 61 / 36 - 1 / (N : ℚ) := by
  induction N, hN using Nat.le_induction with
  | base =>
    have hset : Finset.Icc 1 3 = {1, 2, 3} := by decide
    rw [hset]
    norm_num
  | succ N hN ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
    have hN_pos : (0 : ℚ) < N := Nat.cast_pos.mpr (by omega)
    have hdiff : (0 : ℚ) ≤ 1 / (N : ℚ) - 1 / ((N : ℚ) + 1) - 1 / ((N : ℚ) + 1) ^ 2 := by
      have hid : 1 / (N : ℚ) - 1 / ((N : ℚ) + 1) - 1 / ((N : ℚ) + 1) ^ 2 =
          1 / ((N : ℚ) * ((N : ℚ) + 1) ^ 2) := by
        field_simp
        ring
      rw [hid]
      positivity
    push_cast
    linarith

/-! ## 2. Euler Squarefree-Square Decomposition and `P k` Expansion -/

private theorem sum_inv_divisors_mul_prime {a p : ℕ} (ha : a ≠ 0) (hp : p.Prime)
    (hnot : ¬ p ∣ a) :
    ∑ s ∈ (a * p).divisors, (1 : ℚ) / (s : ℚ) =
      (∑ d ∈ a.divisors, (1 : ℚ) / (d : ℚ)) * (1 + (1 : ℚ) / (p : ℚ)) := by
  have hpart : (a * p).divisors = a.divisors ∪ a.divisors.image (· * p) := by
    ext d
    simp only [Nat.mem_divisors, mul_ne_zero_iff, ne_eq, ha, hp.ne_zero, not_false_eq_true,
      and_self, and_true, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hd
      by_cases hpd : p ∣ d
      · right
        obtain ⟨x, rfl⟩ := hpd
        refine ⟨x, ?_, mul_comm x p⟩
        have hpx : p * x ∣ p * a := by simpa [mul_comm] using hd
        exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hpx
      · left
        have hcop : d.Coprime p := (hp.coprime_iff_not_dvd.mpr hpd).symm
        exact hcop.dvd_of_dvd_mul_right hd
    · rintro (hda | ⟨x, hxa, rfl⟩)
      · exact hda.trans (dvd_mul_right a p)
      · exact mul_dvd_mul hxa dvd_rfl
  have hdisj : Disjoint a.divisors (a.divisors.image (· * p)) := by
    rw [Finset.disjoint_left]
    intro d hd hdim
    rcases Finset.mem_image.mp hdim with ⟨x, _, rfl⟩
    have hdvd : x * p ∣ a := (Nat.mem_divisors.mp hd).1
    exact hnot ((dvd_mul_left p x).trans hdvd)
  rw [hpart, Finset.sum_union hdisj, Finset.sum_image]
  · have hmul_sum : ∑ x ∈ a.divisors, (1 : ℚ) / ((x * p : ℕ) : ℚ) =
        (∑ x ∈ a.divisors, (1 : ℚ) / (x : ℚ)) * ((1 : ℚ) / (p : ℚ)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      push_cast
      ring
    rw [hmul_sum]
    ring
  · intro x _ y _ hxy
    exact mul_right_cancel₀ hp.ne_zero hxy

theorem sum_inv_divisors_primorial (k : ℕ) :
    ∑ s ∈ (primorial k).divisors, (1 : ℚ) / (s : ℚ) = P k := by
  induction k with
  | zero =>
    have h0 : primorial 0 = 1 := by unfold primorial; simp
    have hP : P 0 = 1 := by unfold P; simp
    rw [h0, hP, Nat.divisors_one, Finset.sum_singleton]
    norm_num
  | succ k ih =>
    rw [primorial_succ, P_succ, ← ih]
    refine sum_inv_divisors_mul_prime (primorial_ne_zero k) (nthPrime_prime k) fun hdvd => ?_
    have hmem : nthPrime k ∈ (primorial k).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨nthPrime_prime k, hdvd, primorial_ne_zero k⟩
    rw [primorial_primeFactors, Finset.mem_image] at hmem
    rcases hmem with ⟨i, hi, heq⟩
    have hlt := nthPrime_strictMono (Finset.mem_range.mp hi)
    omega

private noncomputable def sfPart (t : ℕ) : ℕ :=
  ∏ p ∈ t.primeFactors, p ^ (t.factorization p % 2)

private noncomputable def sqRootPart (t : ℕ) : ℕ :=
  ∏ p ∈ t.primeFactors, p ^ (t.factorization p / 2)

private theorem sfPart_pos {t : ℕ} : 0 < sfPart t := by
  unfold sfPart
  exact Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

private theorem sqRootPart_pos {t : ℕ} : 0 < sqRootPart t := by
  unfold sqRootPart
  exact Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

private theorem sfPart_mul_sqRootPart_sq {t : ℕ} (ht : 0 < t) :
    sfPart t * (sqRootPart t) ^ 2 = t := by
  unfold sfPart sqRootPart
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  have heq : ∏ p ∈ t.primeFactors, p ^ (t.factorization p % 2) * (p ^ (t.factorization p / 2)) ^ 2 =
      ∏ p ∈ t.primeFactors, p ^ t.factorization p := by
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  rw [heq]
  exact (Nat.prod_primeFactors_pow_factorization ht.ne').symm

private theorem sfPart_dvd_primorial {t k M : ℕ} (ht0 : 0 < t) (htM : t ≤ M)
    (hM : M < nthPrime k) :
    sfPart t ∣ primorial k := by
  have ht_sub : ∀ p ∈ t.primeFactors, p ∈ (Finset.range k).image nthPrime := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hle : p ≤ t := Nat.le_of_dvd ht0 (Nat.dvd_of_mem_primeFactors hp)
    obtain ⟨i, hi, rfl⟩ := exists_nthPrime_lt_of_prime_lt hpr (lt_of_le_of_lt (hle.trans htM) hM)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
  unfold sfPart
  have h1 : ∏ p ∈ t.primeFactors, p ^ (t.factorization p % 2) ∣
      ∏ p ∈ t.primeFactors, p := by
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p _ => ?_
    have hmod : t.factorization p % 2 ≤ 1 := by omega
    rcases Nat.lt_or_eq_of_le hmod with h0 | h1
    · have : t.factorization p % 2 = 0 := by omega
      rw [this, pow_zero]
      exact one_dvd p
    · rw [h1, pow_one]
  have h2 : ∏ p ∈ t.primeFactors, p ∣ ∏ p ∈ (Finset.range k).image nthPrime, p :=
    Finset.prod_dvd_prod_of_subset _ _ id ht_sub
  have hprim : ∏ p ∈ (Finset.range k).image nthPrime, p = primorial k := by
    unfold primorial
    exact Finset.prod_image (fun x _ y _ h => nthPrime_inj h)
  exact h1.trans (h2.trans (by rw [hprim]))

theorem harmonic_le_sum_inv_sq_mul_P (k M : ℕ) (hM : M < nthPrime k) :
    ∑ t ∈ Finset.Icc 1 M, (1 : ℚ) / (t : ℚ) ≤
      (∑ b ∈ Finset.Icc 1 M, (1 : ℚ) / (b : ℚ) ^ 2) * P k := by
  classical
  let φ : ℕ → ℕ × ℕ := fun t => (sfPart t, sqRootPart t)
  let f : ℕ × ℕ → ℚ := fun x => (1 : ℚ) / ((x.2 : ℚ) ^ 2 * (x.1 : ℚ))
  have hterm : ∀ t ∈ Finset.Icc 1 M, (1 : ℚ) / (t : ℚ) = f (φ t) := by
    intro t ht
    have ht0 : 0 < t := (Finset.mem_Icc.mp ht).1
    have hmul : sfPart t * (sqRootPart t) ^ 2 = t := sfPart_mul_sqRootPart_sq ht0
    simp only [f, φ]
    have hcast : ((sqRootPart t : ℚ) ^ 2 * (sfPart t : ℚ)) = (t : ℚ) := by
      exact_mod_cast (mul_comm (sqRootPart t ^ 2) (sfPart t)).trans hmul
    rw [hcast]
  have hinj : Set.InjOn φ (Finset.Icc 1 M) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have h1 : 0 < t₁ := (Finset.mem_Icc.mp ht₁).1
    have h2 : 0 < t₂ := (Finset.mem_Icc.mp ht₂).1
    have hs : sfPart t₁ = sfPart t₂ := congr_arg Prod.fst heq
    have hb : sqRootPart t₁ = sqRootPart t₂ := congr_arg Prod.snd heq
    calc t₁ = sfPart t₁ * (sqRootPart t₁) ^ 2 := (sfPart_mul_sqRootPart_sq h1).symm
      _ = sfPart t₂ * (sqRootPart t₂) ^ 2 := by rw [hs, hb]
      _ = t₂ := sfPart_mul_sqRootPart_sq h2
  have hsub : (Finset.Icc 1 M).image φ ⊆ (primorial k).divisors ×ˢ Finset.Icc 1 M := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
    have ht1 := (Finset.mem_Icc.mp ht).1
    have ht2 := (Finset.mem_Icc.mp ht).2
    refine Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr
      ⟨sfPart_dvd_primorial ht1 ht2 hM, primorial_ne_zero k⟩, Finset.mem_Icc.mpr ⟨sqRootPart_pos, ?_⟩⟩
    have hmul : sfPart t * (sqRootPart t) ^ 2 = t := sfPart_mul_sqRootPart_sq ht1
    have hsq_le : (sqRootPart t) ^ 2 ≤ t := by
      calc (sqRootPart t) ^ 2 = 1 * (sqRootPart t) ^ 2 := (one_mul _).symm
        _ ≤ sfPart t * (sqRootPart t) ^ 2 := Nat.mul_le_mul_right _ sfPart_pos
        _ = t := hmul
    have hb_le : sqRootPart t ≤ (sqRootPart t) ^ 2 := by
      rw [pow_two]
      exact Nat.le_mul_self _
    exact hb_le.trans (hsq_le.trans ht2)
  have hnonneg : ∀ x ∈ (primorial k).divisors ×ˢ Finset.Icc 1 M, 0 ≤ f x := by
    intro x _
    simp only [f]
    positivity
  calc ∑ t ∈ Finset.Icc 1 M, (1 : ℚ) / (t : ℚ)
      = ∑ t ∈ Finset.Icc 1 M, f (φ t) := Finset.sum_congr rfl hterm
    _ = ∑ x ∈ (Finset.Icc 1 M).image φ, f x := (Finset.sum_image hinj).symm
    _ ≤ ∑ x ∈ (primorial k).divisors ×ˢ Finset.Icc 1 M, f x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun x hx _ => hnonneg x hx
    _ = ∑ s ∈ (primorial k).divisors,
          ∑ b ∈ Finset.Icc 1 M, (1 : ℚ) / (b : ℚ) ^ 2 * (1 / (s : ℚ)) := by
        rw [Finset.sum_product' (primorial k).divisors (Finset.Icc 1 M)
          (fun s b => (1 : ℚ) / ((b : ℚ) ^ 2 * (s : ℚ)))]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => ?_
        ring
    _ = (∑ b ∈ Finset.Icc 1 M, (1 : ℚ) / (b : ℚ) ^ 2) *
          (∑ s ∈ (primorial k).divisors, (1 : ℚ) / (s : ℚ)) := by
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
    _ = (∑ b ∈ Finset.Icc 1 M, (1 : ℚ) / (b : ℚ) ^ 2) * P k := by
        rw [sum_inv_divisors_primorial]

/-! ## 3. Four-Quarter Oresme Lower Bound for Harmonic Sums -/

private theorem block_inv_ge {a s : ℕ} (hs : 0 < s) (ha : 0 < a) :
    (1 : ℚ) / (a : ℚ) ≤ ∑ t ∈ Finset.Icc ((a - 1) * s + 1) (a * s), (1 : ℚ) / (t : ℚ) := by
  have hterm : ∀ t ∈ Finset.Icc ((a - 1) * s + 1) (a * s),
      (1 : ℚ) / ((a * s : ℕ) : ℚ) ≤ (1 : ℚ) / (t : ℚ) := by
    intro t ht
    have ht1 : 0 < t := by have := (Finset.mem_Icc.mp ht).1; omega
    have ht2 : t ≤ a * s := (Finset.mem_Icc.mp ht).2
    have ht_pos : (0 : ℚ) < t := Nat.cast_pos.mpr ht1
    gcongr
  calc (1 : ℚ) / (a : ℚ)
      = (s : ℚ) * ((1 : ℚ) / ((a * s : ℕ) : ℚ)) := by
        have hs_pos : (0 : ℚ) < s := Nat.cast_pos.mpr hs
        have ha_pos : (0 : ℚ) < a := Nat.cast_pos.mpr ha
        push_cast
        field_simp
    _ = ∑ _ ∈ Finset.Icc ((a - 1) * s + 1) (a * s), (1 : ℚ) / ((a * s : ℕ) : ℚ) := by
        rw [Finset.sum_const, Nat.card_Icc]
        have hcard : a * s + 1 - ((a - 1) * s + 1) = s := by
          have : a * s = (a - 1) * s + s := by
            cases a with
            | zero => omega
            | succ a' => simp [Nat.succ_mul]
          omega
        rw [hcard, nsmul_eq_mul]
    _ ≤ ∑ t ∈ Finset.Icc ((a - 1) * s + 1) (a * s), (1 : ℚ) / (t : ℚ) :=
        Finset.sum_le_sum hterm

private theorem sum_Icc_split {a b c : ℕ} (hab : a ≤ b + 1) (hbc : b ≤ c) (f : ℕ → ℚ) :
    ∑ t ∈ Finset.Icc a c, f t =
      (∑ t ∈ Finset.Icc a b, f t) + ∑ t ∈ Finset.Icc (b + 1) c, f t := by
  have hunion : Finset.Icc a c = Finset.Icc a b ∪ Finset.Icc (b + 1) c := by
    ext t
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc a b) (Finset.Icc (b + 1) c) := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    simp only [Finset.mem_Icc] at h1 h2
    omega
  rw [hunion, Finset.sum_union hdisj]

theorem oresme_four_quarter (d : ℕ) (hd : 2 ≤ d) :
    (25 : ℚ) / 12 + (533 / 840) * ((d : ℚ) - 2) ≤
      ∑ t ∈ Finset.Icc 1 (2 ^ d), (1 : ℚ) / (t : ℕ) := by
  induction d, hd using Nat.le_induction with
  | base =>
    have hset : Finset.Icc 1 (2 ^ 2) = {1, 2, 3, 4} := by decide
    rw [hset]
    norm_num
  | succ d hd ih =>
    let s := 2 ^ (d - 2)
    have hs_pos : 0 < s := pow_pos (by norm_num) _
    have h4s : 2 ^ d = 4 * s := by
      have heq : d = (d - 2) + 2 := by omega
      conv_lhs => rw [heq, pow_add]
      ring
    have h8s : 2 ^ (d + 1) = 8 * s := by
      rw [pow_succ, h4s]
      ring
    rw [h8s]
    have hsplit0 : ∑ t ∈ Finset.Icc 1 (8 * s), (1 : ℚ) / (t : ℚ) =
        (∑ t ∈ Finset.Icc 1 (4 * s), (1 : ℚ) / (t : ℚ)) +
        (∑ t ∈ Finset.Icc (4 * s + 1) (5 * s), (1 : ℚ) / (t : ℚ)) +
        (∑ t ∈ Finset.Icc (5 * s + 1) (6 * s), (1 : ℚ) / (t : ℚ)) +
        (∑ t ∈ Finset.Icc (6 * s + 1) (7 * s), (1 : ℚ) / (t : ℚ)) +
        (∑ t ∈ Finset.Icc (7 * s + 1) (8 * s), (1 : ℚ) / (t : ℚ)) := by
      rw [sum_Icc_split (by omega : 1 ≤ 4 * s + 1) (by omega : 4 * s ≤ 8 * s)]
      rw [sum_Icc_split (by omega : 4 * s + 1 ≤ 5 * s + 1) (by omega : 5 * s ≤ 8 * s)]
      rw [sum_Icc_split (by omega : 5 * s + 1 ≤ 6 * s + 1) (by omega : 6 * s ≤ 8 * s)]
      rw [sum_Icc_split (by omega : 6 * s + 1 ≤ 7 * s + 1) (by omega : 7 * s ≤ 8 * s)]
      ring
    have b5 := block_inv_ge hs_pos (by norm_num : 0 < 5)
    have b6 := block_inv_ge hs_pos (by norm_num : 0 < 6)
    have b7 := block_inv_ge hs_pos (by norm_num : 0 < 7)
    have b8 := block_inv_ge hs_pos (by norm_num : 0 < 8)
    simp only [Nat.cast_ofNat] at b5 b6 b7 b8
    have hsum_frac : (1 : ℚ) / 5 + 1 / 6 + 1 / 7 + 1 / 8 = 533 / 840 := by norm_num
    rw [h4s] at ih
    rw [hsplit0]
    push_cast
    linarith

/-! ## 4. Upper Bound on `P j` and Exact Small Primes -/

theorem prod_le_prod_of_subset_of_one_le_rat {ι : Type*}
    {s t : Finset ι} (hst : s ⊆ t) {f : ι → ℚ} (hf : ∀ x ∈ t, 1 ≤ f x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  classical
  have hs_pos : 0 < ∏ x ∈ s, f x :=
    Finset.prod_pos fun x hx => lt_of_lt_of_le zero_lt_one (hf x (hst hx))
  have hdiff_ge : 1 ≤ ∏ x ∈ t \ s, f x :=
    Finset.one_le_prod₀ fun x hx => hf x (Finset.mem_sdiff.mp hx).1
  rw [← Finset.prod_sdiff hst]
  exact le_mul_of_one_le_left hs_pos.le hdiff_ge

private theorem prod_one_add_inv_Icc (M : ℕ) (hM : 2 ≤ M) :
    ∏ u ∈ Finset.Icc 2 M, (1 + (1 : ℚ) / (u : ℚ)) = ((M : ℚ) + 1) / 2 := by
  induction M, hM using Nat.le_induction with
  | base =>
    have hset : Finset.Icc 2 2 = {2} := by decide
    rw [hset]
    norm_num
  | succ M hM ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 2 ≤ M + 1), ih]
    have hM_pos : (0 : ℚ) < (M : ℚ) + 1 := by positivity
    push_cast
    field_simp

theorem P_lt_half_nthPrime (j : ℕ) (hj : 2 ≤ j) : P j < (nthPrime j : ℚ) / 2 := by
  have hP_eq : P j = ∏ p ∈ (Finset.range j).image nthPrime, (1 + (1 : ℚ) / (p : ℚ)) := by
    unfold P
    symm
    exact Finset.prod_image (f := fun p : ℕ => 1 + (1 : ℚ) / (p : ℚ))
      (fun x _ y _ h => nthPrime_inj h)
  have hsub : (Finset.range j).image nthPrime ⊆ Finset.Icc 2 (nthPrime (j - 1)) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
    have hi_lt : i < j := Finset.mem_range.mp hi
    refine Finset.mem_Icc.mpr ⟨(nthPrime_prime i).two_le, ?_⟩
    exact nthPrime_strictMono.monotone (by omega)
  have hge1 : ∀ u ∈ Finset.Icc 2 (nthPrime (j - 1)), (1 : ℚ) ≤ 1 + (1 : ℚ) / (u : ℚ) := by
    intro u hu
    have hu0 : (0 : ℚ) < u := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hu).1; omega)
    exact le_add_of_nonneg_right (by positivity)
  have hle_Icc : P j ≤ ∏ u ∈ Finset.Icc 2 (nthPrime (j - 1)), (1 + (1 : ℚ) / (u : ℚ)) := by
    rw [hP_eq]
    exact prod_le_prod_of_subset_of_one_le_rat hsub hge1
  have h2_le : 2 ≤ nthPrime (j - 1) := (nthPrime_prime (j - 1)).two_le
  rw [prod_one_add_inv_Icc _ h2_le] at hle_Icc
  have hlt_2 : 2 < nthPrime (j - 1) := by
    rw [← Nat.nth_prime_zero_eq_two]
    exact nthPrime_strictMono (by omega)
  have hodd : nthPrime (j - 1) % 2 = 1 := by
    rcases (nthPrime_prime (j - 1)).eq_two_or_odd with h2 | hodd
    · omega
    · exact hodd
  have hnot_prime : ¬ (nthPrime (j - 1) + 1).Prime := by
    intro hp1
    rcases hp1.eq_two_or_odd with h2 | hodd1
    · omega
    · omega
  have hlt_j : nthPrime (j - 1) < nthPrime j := nthPrime_strictMono (by omega)
  have hne : nthPrime (j - 1) + 1 ≠ nthPrime j := fun heq => by
    apply hnot_prime
    rw [heq]
    exact nthPrime_prime j
  have hlt_next : nthPrime (j - 1) + 1 < nthPrime j := by omega
  have hlt_q : ((nthPrime (j - 1) : ℚ) + 1) / 2 < (nthPrime j : ℚ) / 2 := by
    have hlt_q0 : (nthPrime (j - 1) : ℚ) + 1 < (nthPrime j : ℚ) := by exact_mod_cast hlt_next
    linarith
  exact lt_of_le_of_lt hle_Icc hlt_q

theorem nthPrime_succ_eq_of_Ioo {k p q : ℕ} (hk : nthPrime k = p) (hq : q.Prime) (hpq : p < q)
    (hno : ∀ x ∈ Finset.Ioo p q, ¬ x.Prime) :
    nthPrime (k + 1) = q := by
  refine le_antisymm ?_ ?_
  · have hcnt : k < Nat.count Nat.Prime q := by
      rw [lt_nthPrime_iff_count_lt, hk]
      exact hpq
    calc nthPrime (k + 1) ≤ nthPrime (Nat.count Nat.Prime q) := nthPrime_strictMono.monotone hcnt
      _ = q := nthPrime_count hq
  · by_contra hlt
    push Not at hlt
    have hgt : p < nthPrime (k + 1) := by
      rw [← hk]
      exact nthPrime_strictMono (Nat.lt_succ_self k)
    exact hno (nthPrime (k + 1)) (Finset.mem_Ioo.mpr ⟨hgt, hlt⟩) (nthPrime_prime (k + 1))

theorem nthPrime_zero : nthPrime 0 = 2 := Nat.nth_prime_zero_eq_two

theorem nthPrime_one : nthPrime 1 = 3 := by
  exact nthPrime_succ_eq_of_Ioo nthPrime_zero (by decide) (by omega) (by decide)

theorem nthPrime_two : nthPrime 2 = 5 := by
  exact nthPrime_succ_eq_of_Ioo nthPrime_one (by decide) (by omega) (by decide)

theorem nthPrime_three : nthPrime 3 = 7 := by
  exact nthPrime_succ_eq_of_Ioo nthPrime_two (by decide) (by omega) (by decide)

theorem nthPrime_four : nthPrime 4 = 11 := by
  exact nthPrime_succ_eq_of_Ioo nthPrime_three (by decide) (by omega) (by decide)

theorem nthPrime_five : nthPrime 5 = 13 := by
  exact nthPrime_succ_eq_of_Ioo nthPrime_four (by decide) (by omega) (by decide)

theorem nthPrime_six : nthPrime 6 = 17 := by
  exact nthPrime_succ_eq_of_Ioo nthPrime_five (by decide) (by omega) (by decide)

theorem nthPrime_seven : nthPrime 7 = 19 := by
  exact nthPrime_succ_eq_of_Ioo nthPrime_six (by decide) (by omega) (by decide)

theorem primorial_seven : primorial 7 = 510510 := by
  unfold primorial
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_zero]
  rw [nthPrime_zero, nthPrime_one, nthPrime_two, nthPrime_three,
      nthPrime_four, nthPrime_five, nthPrime_six]
  norm_num

theorem P_seven : P 7 = 41472 / 12155 := by
  unfold P
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_zero]
  rw [nthPrime_zero, nthPrime_one, nthPrime_two, nthPrime_three,
      nthPrime_four, nthPrime_five, nthPrime_six]
  norm_num

/-! ## 5. General Case Induction `j ≥ 7` -/

theorem exists_pow2_le_primorial_and_bound (j : ℕ) (hj : 7 ≤ j) :
    ∃ d : ℕ, 2 ≤ d ∧ 2 ^ d ≤ primorial j ∧
      (61 : ℚ) / 18 * P j ≤ (25 : ℚ) / 12 + (533 / 840) * ((d : ℚ) - 2) := by
  induction j, hj using Nat.le_induction with
  | base =>
    refine ⟨18, by omega, ?_, ?_⟩
    · rw [primorial_seven]
      norm_num
    · rw [P_seven]
      norm_num
  | succ j hj ih =>
    rcases ih with ⟨d, hd2, hpow, hbound⟩
    refine ⟨d + 4, by omega, ?_, ?_⟩
    · have h19 : 19 ≤ nthPrime j := by
        rw [← nthPrime_seven]
        exact nthPrime_strictMono.monotone hj
      have h16 : 2 ^ 4 ≤ nthPrime j := by omega
      rw [pow_add, primorial_succ]
      exact Nat.mul_le_mul hpow h16
    · have hj2 : 2 ≤ j := by omega
      have hPlt : P j < (nthPrime j : ℚ) / 2 := P_lt_half_nthPrime j hj2
      have hp_pos : (0 : ℚ) < nthPrime j := Nat.cast_pos.mpr (nthPrime_pos j)
      have hPdiv : P j / (nthPrime j : ℚ) < 1 / 2 := by
        rw [div_lt_iff₀ hp_pos]
        linarith
      have hPsucc : P (j + 1) = P j + P j / (nthPrime j : ℚ) := by
        rw [P_succ]
        ring
      rw [hPsucc]
      push_cast
      linarith

theorem two_lt_sigmaStar_div_of_seven_le {m k : ℕ} (hm0 : 0 < m) (hm_lt : m < nthPrime k)
    (hj : 7 ≤ m.primeFactors.card) :
    (2 : ℚ) < (sigmaStar (m * primorial k) : ℚ) / (m * primorial k : ℕ) := by
  let j := m.primeFactors.card
  obtain ⟨d, hd2, hpow, hbound⟩ := exists_pow2_le_primorial_and_bound j hj
  have hM_le_m : 2 ^ d ≤ m := hpow.trans (primorial_card_le_self hm0)
  have hM_lt : 2 ^ d < nthPrime k := lt_of_le_of_lt hM_le_m hm_lt
  have h3_le_M : 3 ≤ 2 ^ d := by
    have h4 : 2 ^ 2 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd2
    omega
  have h_oresme := oresme_four_quarter d hd2
  have h_harm := harmonic_le_sum_inv_sq_mul_P k (2 ^ d) hM_lt
  have h_sq := sum_inv_sq_le (2 ^ d) h3_le_M
  have h_sq_strict : ∑ b ∈ Finset.Icc (1 : ℕ) (2 ^ d), (1 : ℚ) / (b : ℚ) ^ 2 < 61 / 36 := by
    have hinv_pos : (0 : ℚ) < 1 / ((2 ^ d : ℕ) : ℚ) := by positivity
    linarith
  have hP_k_pos : 0 < P k := P_pos k
  have h_chain : (61 : ℚ) / 18 * P j < (61 : ℚ) / 36 * P k := by
    calc (61 : ℚ) / 18 * P j
        ≤ (25 : ℚ) / 12 + (533 / 840) * ((d : ℚ) - 2) := hbound
      _ ≤ ∑ t ∈ Finset.Icc (1 : ℕ) (2 ^ d), (1 : ℚ) / (t : ℚ) := h_oresme
      _ ≤ (∑ b ∈ Finset.Icc (1 : ℕ) (2 ^ d), (1 : ℚ) / (b : ℚ) ^ 2) * P k := h_harm
      _ < (61 : ℚ) / 36 * P k := mul_lt_mul_of_pos_right h_sq_strict hP_k_pos
  have h_two_P : 2 * P j < P k := by linarith
  have hj_pos : 1 ≤ j := by omega
  have hP_j_pos : 0 < P j := P_pos j
  have h2_lt_div : 2 < P k / P j := (lt_div_iff₀ hP_j_pos).mpr h_two_P
  exact lt_trans h2_lt_div (P_div_P_lt_sigmaStar_div hm0 hm_lt hj_pos)

end Karttunen
