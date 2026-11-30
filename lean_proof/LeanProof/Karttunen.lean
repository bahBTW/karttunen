import LeanProof.GeneralCase

/-!
# Karttunen's Divisor-Sum Conjectures: Complete Proof

Completes the finite cases `j ≤ 6` using chunked kernel-verified rational bounds
(no `native_decide`, no `sorry`) and proves all five main theorems:
- `karttunen_conjecture`
- `karttunen_oeis_A401714_le_A401715`
- `karttunen_oeis_A363082_sub_A389216`
- `karttunen_equality_cases`
- `karttunen_unitary_abundant`
-/

namespace Karttunen

open scoped BigOperators

/-! ## 1. List Product Bridges to `P k` and `sigmaStar` -/

private theorem list_prod_map_eq_toFinset_prod (L : List ℕ) (hnd : L.Nodup) (f : ℕ → ℚ) :
    (L.map f).prod = ∏ p ∈ L.toFinset, f p := by
  induction L with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.prod_cons, List.toFinset_cons,
      Finset.prod_insert (by simpa using hnd.1), ih hnd.2]

theorem prod_list_le_P {L : List ℕ} {k : ℕ} (hnd : L.Nodup) (hp : ∀ p ∈ L, p.Prime)
    (hlt : ∀ p ∈ L, p < nthPrime k) :
    (L.map fun p : ℕ => (1 : ℚ) + 1 / (p : ℚ)).prod ≤ P k := by
  rw [list_prod_map_eq_toFinset_prod L hnd]
  have hsub : L.toFinset ⊆ (Finset.range k).image nthPrime := by
    intro p hpm
    have hpL : p ∈ L := List.mem_toFinset.mp hpm
    obtain ⟨i, hi, hi_eq⟩ := exists_nthPrime_lt_of_prime_lt (hp p hpL) (hlt p hpL)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, hi_eq⟩
  have hge1 : ∀ p ∈ (Finset.range k).image nthPrime, (1 : ℚ) ≤ 1 + 1 / (p : ℚ) := by
    intro p hpm
    rcases Finset.mem_image.mp hpm with ⟨i, _, rfl⟩
    have hi : (0 : ℚ) < nthPrime i := Nat.cast_pos.mpr (nthPrime_pos i)
    exact le_add_of_nonneg_right (by positivity)
  have hle := prod_le_prod_of_subset_of_one_le_rat hsub hge1
  have hPk : ∏ p ∈ (Finset.range k).image nthPrime, ((1 : ℚ) + 1 / (p : ℚ)) = P k := by
    unfold P
    exact Finset.prod_image (fun x _ y _ h => nthPrime_inj h)
  exact hle.trans_eq hPk

theorem prod_pairs_le_sigmaStar_div {m k : ℕ} (hm0 : 0 < m) (hm_lt : m < nthPrime k)
    (ps : List (ℕ × ℕ)) (hnd : (ps.map Prod.fst).Nodup)
    (hp : ∀ x ∈ ps, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ m) :
    (ps.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod ≤
      (sigmaStar (m * primorial k) : ℚ) / (m * primorial k : ℕ) := by
  have h1 : (ps.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod ≤
      (ps.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ (m.factorization x.1 + 1)).prod := by
    induction ps with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons]
      have ha := hp a List.mem_cons_self
      have hl : ∀ x ∈ l, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ m :=
        fun x hx => hp x (List.mem_cons_of_mem a hx)
      have ih' := ih (List.nodup_cons.mp hnd).2 hl
      have hfac_lt : m.factorization a.1 < a.2 := by
        by_contra hle
        push Not at hle
        exact ha.2.2 ((ha.1.pow_dvd_iff_le_factorization hm0.ne').mpr hle)
      have ha_pos : (0 : ℚ) < (a.1 : ℚ) := Nat.cast_pos.mpr ha.1.pos
      have ha1 : (1 : ℚ) ≤ (a.1 : ℚ) := by exact_mod_cast ha.1.one_lt.le
      have hpow_le : (a.1 : ℚ) ^ (m.factorization a.1 + 1) ≤ (a.1 : ℚ) ^ a.2 :=
        pow_le_pow_right₀ ha1 (by omega)
      have hterm : (1 : ℚ) + 1 / (a.1 : ℚ) ^ a.2 ≤
          1 + 1 / (a.1 : ℚ) ^ (m.factorization a.1 + 1) := by
        gcongr
      exact mul_le_mul hterm ih' (by
        refine List.prod_nonneg ?_
        intro q hq
        rcases List.mem_map.mp hq with ⟨x, _, rfl⟩
        positivity) (by positivity)
  have h2 : (ps.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ (m.factorization x.1 + 1)).prod =
      ∏ p ∈ (ps.map Prod.fst).toFinset,
        ((1 : ℚ) + 1 / (p : ℚ) ^ (m.factorization p + 1)) := by
    rw [← list_prod_map_eq_toFinset_prod (ps.map Prod.fst) hnd]
    rw [List.map_map]
    rfl
  have hsub : (ps.map Prod.fst).toFinset ⊆ (Finset.range k).image nthPrime := by
    intro p hpm
    have hpL : p ∈ ps.map Prod.fst := List.mem_toFinset.mp hpm
    rcases List.mem_map.mp hpL with ⟨x, hx, rfl⟩
    have hpx := hp x hx
    obtain ⟨i, hi, hi_eq⟩ := exists_nthPrime_lt_of_prime_lt hpx.1 hpx.2.1
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, hi_eq⟩
  have hge1 : ∀ p ∈ (Finset.range k).image nthPrime,
      (1 : ℚ) ≤ 1 + 1 / (p : ℚ) ^ (m.factorization p + 1) := by
    intro p hpm
    rcases Finset.mem_image.mp hpm with ⟨i, _, rfl⟩
    have hi : (0 : ℚ) < nthPrime i := Nat.cast_pos.mpr (nthPrime_pos i)
    exact le_add_of_nonneg_right (by positivity)
  have h3 := prod_le_prod_of_subset_of_one_le_rat hsub hge1
  have h4 : ∏ p ∈ (Finset.range k).image nthPrime,
        ((1 : ℚ) + 1 / (p : ℚ) ^ (m.factorization p + 1)) =
      (sigmaStar (m * primorial k) : ℚ) / (m * primorial k : ℕ) := by
    rw [sigmaStar_div_primorial hm0 hm_lt]
    exact Finset.prod_image (fun x _ y _ h => nthPrime_inj h)
  exact h1.trans (h2 ▸ h3.trans_eq h4)

private theorem prod_append_ge {α : Type*} {l₁ l₂ : List α} {f : α → ℚ} {a b : ℚ}
    (ha : a ≤ (l₁.map f).prod) (hb : b ≤ (l₂.map f).prod) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) :
    a * b ≤ ((l₁ ++ l₂).map f).prod := by
  rw [List.map_append, List.prod_append]
  exact mul_le_mul ha hb hb0 (le_trans ha0 ha)

/-! ## 2. Exact `primorial` and `P` Values for `k ≤ 6` -/

theorem primorial_zero : primorial 0 = 1 := by unfold primorial; simp
theorem primorial_one : primorial 1 = 2 := by
  unfold primorial; rw [Finset.prod_range_one, nthPrime_zero]
theorem primorial_two : primorial 2 = 6 := by
  unfold primorial
  rw [Finset.prod_range_succ, Finset.prod_range_one, nthPrime_zero, nthPrime_one]
  norm_num
theorem primorial_three : primorial 3 = 30 := by
  rw [primorial_succ, primorial_two, nthPrime_two]
theorem primorial_four : primorial 4 = 210 := by
  rw [primorial_succ, primorial_three, nthPrime_three]
theorem primorial_five : primorial 5 = 2310 := by
  rw [primorial_succ, primorial_four, nthPrime_four]
theorem primorial_six : primorial 6 = 30030 := by
  rw [primorial_succ, primorial_five, nthPrime_five]

theorem P_zero : P 0 = 1 := by unfold P; simp
theorem P_one : P 1 = 3 / 2 := by
  unfold P; rw [Finset.prod_range_one, nthPrime_zero]; norm_num
theorem P_two : P 2 = 2 := by
  rw [P_succ, P_one, nthPrime_one]; norm_num
theorem P_three : P 3 = 12 / 5 := by
  rw [P_succ, P_two, nthPrime_two]; norm_num
theorem P_four : P 4 = 96 / 35 := by
  rw [P_succ, P_three, nthPrime_three]; norm_num
theorem P_five : P 5 = 1152 / 385 := by
  rw [P_succ, P_four, nthPrime_four]; norm_num
theorem P_six : P 6 = 2304 / 715 := by
  rw [P_succ, P_five, nthPrime_five]; norm_num

/-! ## 3. Chunked Kernel-Verified Lower Bounds on `P k` -/

private def c0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19]
private theorem c0_primes : ∀ p ∈ c0, p.Prime := by
  intro p hp
  simp only [c0, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem c0_bound :
    (3591 : ℚ) / 1000 ≤ (c0.map fun p : ℕ => (1 : ℚ) + 1 / (p : ℚ)).prod := by
  dsimp only [c0, List.map, List.prod_cons, List.prod_nil]
  norm_num

private def c1 : List ℕ := [23, 29, 31, 37, 41, 43, 47, 53]
private theorem c1_primes : ∀ p ∈ c1, p.Prime := by
  intro p hp
  simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem c1_bound :
    (1248 : ℚ) / 1000 ≤ (c1.map fun p : ℕ => (1 : ℚ) + 1 / (p : ℚ)).prod := by
  dsimp only [c1, List.map, List.prod_cons, List.prod_nil]
  norm_num

private def c2 : List ℕ := [59, 61, 67, 71, 73, 79, 83, 89]
private theorem c2_primes : ∀ p ∈ c2, p.Prime := by
  intro p hp
  simp only [c2, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem c2_bound :
    (1117 : ℚ) / 1000 ≤ (c2.map fun p : ℕ => (1 : ℚ) + 1 / (p : ℚ)).prod := by
  dsimp only [c2, List.map, List.prod_cons, List.prod_nil]
  norm_num

private def c3 : List ℕ := [97, 101, 103, 107, 109, 113, 127, 131]
private theorem c3_primes : ∀ p ∈ c3, p.Prime := by
  intro p hp
  simp only [c3, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem c3_bound :
    (1075 : ℚ) / 1000 ≤ (c3.map fun p : ℕ => (1 : ℚ) + 1 / (p : ℚ)).prod := by
  dsimp only [c3, List.map, List.prod_cons, List.prod_nil]
  norm_num

private def c4 : List ℕ := [137, 139, 149, 151, 157, 163, 167, 173]
private theorem c4_primes : ∀ p ∈ c4, p.Prime := by
  intro p hp
  simp only [c4, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem c4_bound :
    (1053 : ℚ) / 1000 ≤ (c4.map fun p : ℕ => (1 : ℚ) + 1 / (p : ℚ)).prod := by
  dsimp only [c4, List.map, List.prod_cons, List.prod_nil]
  norm_num

private def c5 : List ℕ := [179, 181, 191, 193, 197, 199, 211, 223]
private theorem c5_primes : ∀ p ∈ c5, p.Prime := by
  intro p hp
  simp only [c5, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem c5_bound :
    (1041 : ℚ) / 1000 ≤ (c5.map fun p : ℕ => (1 : ℚ) + 1 / (p : ℚ)).prod := by
  dsimp only [c5, List.map, List.prod_cons, List.prod_nil]
  norm_num

private def c6 : List ℕ := [227, 229, 233, 239, 241, 251, 257, 263]
private theorem c6_primes : ∀ p ∈ c6, p.Prime := by
  intro p hp
  simp only [c6, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem c6_bound :
    (1033 : ℚ) / 1000 ≤ (c6.map fun p : ℕ => (1 : ℚ) + 1 / (p : ℚ)).prod := by
  dsimp only [c6, List.map, List.prod_cons, List.prod_nil]
  norm_num

private def c7 : List ℕ := [269, 271, 277, 281, 283, 293, 307, 311]
private theorem c7_primes : ∀ p ∈ c7, p.Prime := by
  intro p hp
  simp only [c7, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem c7_bound :
    (1028 : ℚ) / 1000 ≤ (c7.map fun p : ℕ => (1 : ℚ) + 1 / (p : ℚ)).prod := by
  dsimp only [c7, List.map, List.prod_cons, List.prod_nil]
  norm_num

private def c8 : List ℕ := [313, 317, 331, 337, 347, 349, 353, 359]
private theorem c8_primes : ∀ p ∈ c8, p.Prime := by
  intro p hp
  simp only [c8, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem c8_bound :
    (1023 : ℚ) / 1000 ≤ (c8.map fun p : ℕ => (1 : ℚ) + 1 / (p : ℚ)).prod := by
  dsimp only [c8, List.map, List.prod_cons, List.prod_nil]
  norm_num

private def s6 : List ℕ := [2, 3, 5, 7, 11, 13]
private theorem s6_primes : ∀ p ∈ s6, p.Prime := by
  intro p hp
  simp only [s6, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem s6_bound :
    (3222 : ℚ) / 1000 ≤ (s6.map fun p : ℕ => (1 : ℚ) + 1 / (p : ℚ)).prod := by
  dsimp only [s6, List.map, List.prod_cons, List.prod_nil]
  norm_num

private def s11t : List ℕ := [23, 29, 31]
private theorem s11t_primes : ∀ p ∈ s11t, p.Prime := by
  intro p hp
  simp only [s11t, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num
private theorem s11t_bound :
    (1114 : ℚ) / 1000 ≤ (s11t.map fun p : ℕ => (1 : ℚ) + 1 / (p : ℚ)).prod := by
  dsimp only [s11t, List.map, List.prod_cons, List.prod_nil]
  norm_num

private def s21t : List ℕ := [59, 61, 67, 71, 73]
private theorem s21t_primes : ∀ p ∈ s21t, p.Prime := by
  intro p hp
  simp only [s21t, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
private theorem s21t_bound :
    (1078 : ℚ) / 1000 ≤ (s21t.map fun p : ℕ => (1 : ℚ) + 1 / (p : ℚ)).prod := by
  dsimp only [s21t, List.map, List.prod_cons, List.prod_nil]
  norm_num

private def s35t : List ℕ := [137, 139, 149]
private theorem s35t_primes : ∀ p ∈ s35t, p.Prime := by
  intro p hp
  simp only [s35t, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num
private theorem s35t_bound :
    (1021 : ℚ) / 1000 ≤ (s35t.map fun p : ℕ => (1 : ℚ) + 1 / (p : ℚ)).prod := by
  dsimp only [s35t, List.map, List.prod_cons, List.prod_nil]
  norm_num

private def s52t : List ℕ := [227, 229, 233, 239]
private theorem s52t_primes : ∀ p ∈ s52t, p.Prime := by
  intro p hp
  simp only [s52t, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num
private theorem s52t_bound :
    (1017 : ℚ) / 1000 ≤ (s52t.map fun p : ℕ => (1 : ℚ) + 1 / (p : ℚ)).prod := by
  dsimp only [s52t, List.map, List.prod_cons, List.prod_nil]
  norm_num

private def s75t : List ℕ := [367, 373, 379]
private theorem s75t_primes : ∀ p ∈ s75t, p.Prime := by
  intro p hp
  simp only [s75t, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num
private theorem s75t_bound :
    (1008 : ℚ) / 1000 ≤ (s75t.map fun p : ℕ => (1 : ℚ) + 1 / (p : ℚ)).prod := by
  dsimp only [s75t, List.map, List.prod_cons, List.prod_nil]
  norm_num

private def S6 : List ℕ := s6
private theorem S6_nodup : S6.Nodup := by decide
private theorem S6_le : ∀ p ∈ S6, p ≤ 13 := by decide
private theorem S6_primes : ∀ p ∈ S6, p.Prime := s6_primes
private theorem S6_gt : (3 : ℚ) < (S6.map fun p : ℕ => (1 : ℚ) + 1 / (p : ℚ)).prod := by
  have h := s6_bound
  have hlt : (3 : ℚ) < (3222 : ℚ) / 1000 := by norm_num
  dsimp only [S6]
  exact lt_of_lt_of_le hlt h
theorem P_gt_three_of_gt_13 {k : ℕ} (hk : 13 < nthPrime k) : (3 : ℚ) < P k := by
  have hle := prod_list_le_P S6_nodup S6_primes fun p hp => lt_of_le_of_lt (S6_le p hp) hk
  exact lt_of_lt_of_le S6_gt hle

private def S11 : List ℕ := c0 ++ s11t
private theorem S11_nodup : S11.Nodup := by decide
private theorem S11_le : ∀ p ∈ S11, p ≤ 31 := by decide
private theorem S11_primes : ∀ p ∈ S11, p.Prime := by
  intro p hp
  dsimp only [S11] at hp
  simp only [List.mem_append, or_assoc] at hp
  rcases hp with h | h
  · exact c0_primes p h
  · exact s11t_primes p h
private theorem S11_gt : (4 : ℚ) < (S11.map fun p : ℕ => (1 : ℚ) + 1 / (p : ℚ)).prod := by
  have hb0 := c0_bound
  have hb1 := prod_append_ge hb0 s11t_bound (by norm_num) (by norm_num)
  have hfin : (4 : ℚ) < (2000187 : ℚ) / 500000 := by norm_num
  dsimp only [S11]
  linarith [hb1]
theorem P_gt_four_of_gt_31 {k : ℕ} (hk : 31 < nthPrime k) : (4 : ℚ) < P k := by
  have hle := prod_list_le_P S11_nodup S11_primes fun p hp => lt_of_le_of_lt (S11_le p hp) hk
  exact lt_of_lt_of_le S11_gt hle

private def S21 : List ℕ := c0 ++ c1 ++ s21t
private theorem S21_nodup : S21.Nodup := by decide
private theorem S21_le : ∀ p ∈ S21, p ≤ 73 := by decide
private theorem S21_primes : ∀ p ∈ S21, p.Prime := by
  intro p hp
  dsimp only [S21] at hp
  simp only [List.mem_append, or_assoc] at hp
  rcases hp with h | h | h
  · exact c0_primes p h
  · exact c1_primes p h
  · exact s21t_primes p h
private theorem S21_gt : (24 / 5 : ℚ) < (S21.map fun p : ℕ => (1 : ℚ) + 1 / (p : ℚ)).prod := by
  have hb0 := c0_bound
  have hb1 := prod_append_ge hb0 c1_bound (by norm_num) (by norm_num)
  have hb2 := prod_append_ge hb1 s21t_bound (by norm_num) (by norm_num)
  have hfin : (24 / 5 : ℚ) < (75486411 : ℚ) / 15625000 := by norm_num
  dsimp only [S21]
  linarith [hb2]
theorem P_gt_24_5_of_gt_73 {k : ℕ} (hk : 73 < nthPrime k) : (24 / 5 : ℚ) < P k := by
  have hle := prod_list_le_P S21_nodup S21_primes fun p hp => lt_of_le_of_lt (S21_le p hp) hk
  exact lt_of_lt_of_le S21_gt hle

private def S35 : List ℕ := c0 ++ c1 ++ c2 ++ c3 ++ s35t
private theorem S35_nodup : S35.Nodup := by decide
private theorem S35_le : ∀ p ∈ S35, p ≤ 149 := by decide
private theorem S35_primes : ∀ p ∈ S35, p.Prime := by
  intro p hp
  dsimp only [S35] at hp
  simp only [List.mem_append, or_assoc] at hp
  rcases hp with h | h | h | h | h
  · exact c0_primes p h
  · exact c1_primes p h
  · exact c2_primes p h
  · exact c3_primes p h
  · exact s35t_primes p h
private theorem S35_gt : (192 / 35 : ℚ) < (S35.map fun p : ℕ => (1 : ℚ) + 1 / (p : ℚ)).prod := by
  have hb0 := c0_bound
  have hb1 := prod_append_ge hb0 c1_bound (by norm_num) (by norm_num)
  have hb2 := prod_append_ge hb1 c2_bound (by norm_num) (by norm_num)
  have hb3 := prod_append_ge hb2 c3_bound (by norm_num) (by norm_num)
  have hb4 := prod_append_ge hb3 s35t_bound (by norm_num) (by norm_num)
  have hfin : (192 / 35 : ℚ) < (6867954082899 : ℚ) / 1250000000000 := by norm_num
  dsimp only [S35]
  linarith [hb4]
theorem P_gt_192_35_of_gt_149 {k : ℕ} (hk : 149 < nthPrime k) : (192 / 35 : ℚ) < P k := by
  have hle := prod_list_le_P S35_nodup S35_primes fun p hp => lt_of_le_of_lt (S35_le p hp) hk
  exact lt_of_lt_of_le S35_gt hle

private def S52 : List ℕ := c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ s52t
private theorem S52_nodup : S52.Nodup := by decide
private theorem S52_le : ∀ p ∈ S52, p ≤ 239 := by decide
private theorem S52_primes : ∀ p ∈ S52, p.Prime := by
  intro p hp
  dsimp only [S52] at hp
  simp only [List.mem_append, or_assoc] at hp
  rcases hp with h | h | h | h | h | h | h
  · exact c0_primes p h
  · exact c1_primes p h
  · exact c2_primes p h
  · exact c3_primes p h
  · exact c4_primes p h
  · exact c5_primes p h
  · exact s52t_primes p h
private theorem S52_gt : (2304 / 385 : ℚ) < (S52.map fun p : ℕ => (1 : ℚ) + 1 / (p : ℚ)).prod := by
  have hb0 := c0_bound
  have hb1 := prod_append_ge hb0 c1_bound (by norm_num) (by norm_num)
  have hb2 := prod_append_ge hb1 c2_bound (by norm_num) (by norm_num)
  have hb3 := prod_append_ge hb2 c3_bound (by norm_num) (by norm_num)
  have hb4 := prod_append_ge hb3 c4_bound (by norm_num) (by norm_num)
  have hb5 := prod_append_ge hb4 c5_bound (by norm_num) (by norm_num)
  have hb6 := prod_append_ge hb5 s52t_bound (by norm_num) (by norm_num)
  have hfin : (2304 / 385 : ℚ) < (7498971351654434379 : ℚ) / 1250000000000000000 := by norm_num
  dsimp only [S52]
  linarith [hb6]
theorem P_gt_2304_385_of_gt_239 {k : ℕ} (hk : 239 < nthPrime k) : (2304 / 385 : ℚ) < P k := by
  have hle := prod_list_le_P S52_nodup S52_primes fun p hp => lt_of_le_of_lt (S52_le p hp) hk
  exact lt_of_lt_of_le S52_gt hle

private def S75 : List ℕ := c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ s75t
private theorem S75_nodup : S75.Nodup := by decide
private theorem S75_le : ∀ p ∈ S75, p ≤ 379 := by decide
private theorem S75_primes : ∀ p ∈ S75, p.Prime := by
  intro p hp
  dsimp only [S75] at hp
  simp only [List.mem_append, or_assoc] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h
  · exact c0_primes p h
  · exact c1_primes p h
  · exact c2_primes p h
  · exact c3_primes p h
  · exact c4_primes p h
  · exact c5_primes p h
  · exact c6_primes p h
  · exact c7_primes p h
  · exact c8_primes p h
  · exact s75t_primes p h
private theorem S75_gt : (4608 / 715 : ℚ) < (S75.map fun p : ℕ => (1 : ℚ) + 1 / (p : ℚ)).prod := by
  have hb0 := c0_bound
  have hb1 := prod_append_ge hb0 c1_bound (by norm_num) (by norm_num)
  have hb2 := prod_append_ge hb1 c2_bound (by norm_num) (by norm_num)
  have hb3 := prod_append_ge hb2 c3_bound (by norm_num) (by norm_num)
  have hb4 := prod_append_ge hb3 c4_bound (by norm_num) (by norm_num)
  have hb5 := prod_append_ge hb4 c5_bound (by norm_num) (by norm_num)
  have hb6 := prod_append_ge hb5 c6_bound (by norm_num) (by norm_num)
  have hb7 := prod_append_ge hb6 c7_bound (by norm_num) (by norm_num)
  have hb8 := prod_append_ge hb7 c8_bound (by norm_num) (by norm_num)
  have hb9 := prod_append_ge hb8 s75t_bound (by norm_num) (by norm_num)
  have hfin : (4608 / 715 : ℚ) < (126162524198396249269308603 : ℚ) / 19531250000000000000000000 := by norm_num
  dsimp only [S75]
  linarith [hb9]
theorem P_gt_4608_715_of_gt_379 {k : ℕ} (hk : 379 < nthPrime k) : (4608 / 715 : ℚ) < P k := by
  have hle := prod_list_le_P S75_nodup S75_primes fun p hp => lt_of_le_of_lt (S75_le p hp) hk
  exact lt_of_lt_of_le S75_gt hle

/-! ## 4. Finite Classifications for `j ∈ {1, 2, 3}` -/

private theorem mem_primesLT13 {p : ℕ} (hp : p < 13) : p.Prime ↔ p ∈ [2, 3, 5, 7, 11] := by
  constructor
  · intro hpr
    interval_cases p <;> (try norm_num at hpr) <;> norm_num
  · intro hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem mem_primesLT16 {p : ℕ} (hp : p < 16) :
    p.Prime ↔ p ∈ [2, 3, 5, 7, 11, 13] := by
  constructor
  · intro hpr
    interval_cases p <;> (try norm_num at hpr) <;> norm_num
  · intro hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem card_primeFactors_eq_filter_length {m : ℕ} (hm0 : 0 < m) (ps : List ℕ)
    (hnd : ps.Nodup) (hpr : ∀ p ∈ ps, p.Prime) (hsub : ∀ p ∈ m.primeFactors, p ∈ ps) :
    m.primeFactors.card = (ps.filter (fun p => m % p == 0)).length := by
  classical
  have hset : m.primeFactors = (ps.filter (fun p => m % p == 0)).toFinset := by
    ext p
    simp only [Nat.mem_primeFactors, ne_eq, hm0.ne', not_false_eq_true, and_true,
      List.mem_toFinset, List.mem_filter, beq_iff_eq, Nat.dvd_iff_mod_eq_zero]
    constructor
    · intro h
      refine ⟨hsub p (Nat.mem_primeFactors.mpr ⟨h.1, Nat.dvd_of_mod_eq_zero h.2, hm0.ne'⟩), h.2⟩
    · rintro ⟨hps, hmod⟩
      exact ⟨hpr p hps, hmod⟩
  rw [hset, List.toFinset_card_of_nodup (hnd.filter _)]

private theorem j3_classify {m : ℕ} (hm0 : 0 < m) (hm73 : m < 73)
    (hcard : m.primeFactors.card = 3) :
    m ∈ [30, 42, 60, 66, 70] := by
  have hm30 : 30 ≤ m := by
    calc 30 = primorial 3 := primorial_three.symm
      _ = primorial m.primeFactors.card := by rw [hcard]
      _ ≤ m := primorial_card_le_self hm0
  have hsub : ∀ p ∈ m.primeFactors, p ∈ [2, 3, 5, 7, 11] := by
    intro p hp
    let e := m.primeFactors.orderEmbOfFin hcard
    have hpr_all : ∀ q ∈ m.primeFactors, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors hq
    have he0_nt : nthPrime 0 ≤ e 0 := nthPrime_le_orderEmb hpr_all hcard 0
    have he1_nt : nthPrime 1 ≤ e 1 := nthPrime_le_orderEmb hpr_all hcard 1
    have he0 : 2 ≤ e 0 := by rwa [nthPrime_zero] at he0_nt
    have he1 : 3 ≤ e 1 := by rwa [nthPrime_one] at he1_nt
    have he_mem : ∃ i : Fin 3, e i = p := by
      have hp' : p ∈ Set.range e := by simpa [e, Finset.range_orderEmbOfFin] using hp
      exact hp'
    rcases he_mem with ⟨i, rfl⟩
    have hle_e2 : e i ≤ e 2 := e.monotone (by fin_cases i <;> decide)
    have hprod_eq : ∏ q ∈ m.primeFactors, q = e 0 * e 1 * e 2 := by
      rw [← Finset.prod_coe_sort m.primeFactors]
      have hbij : ∏ q : m.primeFactors, (q : ℕ) = ∏ r : Fin 3, e r := by
        symm
        refine Finset.prod_bij (fun r _ => ⟨e r, Finset.orderEmbOfFin_mem m.primeFactors hcard r⟩)
          (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
        · intro a _ b _ h; exact e.injective (congr_arg Subtype.val h)
        · intro ⟨q, hq⟩ _
          have hq' : q ∈ Set.range e := by simpa [e, Finset.range_orderEmbOfFin] using hq
          rcases hq' with ⟨r, hr⟩
          exact ⟨r, Finset.mem_univ _, Subtype.ext hr⟩
      rw [hbij, Fin.prod_univ_three]
    have hprod_le : e 0 * e 1 * e 2 ≤ m := by
      rw [← hprod_eq]
      exact Nat.le_of_dvd hm0 (Nat.prod_primeFactors_dvd m)
    have h23 : 6 ≤ e 0 * e 1 := Nat.mul_le_mul he0 he1
    have h6 : 6 * e 2 ≤ e 0 * e 1 * e 2 := Nat.mul_le_mul_right (e 2) h23
    have he2_lt : e 2 < 13 := by omega
    have hpi : (e i).Prime := Nat.prime_of_mem_primeFactors
      (Finset.orderEmbOfFin_mem m.primeFactors hcard i)
    exact (mem_primesLT13 (lt_of_le_of_lt hle_e2 he2_lt)).mp hpi
  have hps_prime : ∀ p ∈ ([2, 3, 5, 7, 11] : List ℕ), p.Prime := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hlen : ([2, 3, 5, 7, 11].filter (fun p => m % p == 0)).length = 3 := by
    rw [← card_primeFactors_eq_filter_length hm0 _ (by decide) hps_prime hsub]
    exact hcard
  have hdec : ∀ x ∈ List.range 73, 30 ≤ x →
      ([2, 3, 5, 7, 11].filter (fun p => x % p == 0)).length = 3 →
      x ∈ [30, 42, 60, 66, 70] := by decide
  exact hdec m (List.mem_range.mpr hm73) hm30 hlen

private theorem j2_classify {m : ℕ} (hm0 : 0 < m) (hm31 : m < 31)
    (hcard : m.primeFactors.card = 2) :
    m ∈ [6, 10, 12, 14, 15, 18, 20, 21, 22, 24, 26, 28] := by
  have hm6 : 6 ≤ m := by
    calc 6 = primorial 2 := primorial_two.symm
      _ = primorial m.primeFactors.card := by rw [hcard]
      _ ≤ m := primorial_card_le_self hm0
  have hsub : ∀ p ∈ m.primeFactors, p ∈ [2, 3, 5, 7, 11, 13] := by
    intro p hp
    let e := m.primeFactors.orderEmbOfFin hcard
    have hpr_all : ∀ q ∈ m.primeFactors, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors hq
    have he0_nt : nthPrime 0 ≤ e 0 := nthPrime_le_orderEmb hpr_all hcard 0
    have he0 : 2 ≤ e 0 := by rwa [nthPrime_zero] at he0_nt
    have he_mem : ∃ i : Fin 2, e i = p := by
      have hp' : p ∈ Set.range e := by simpa [e, Finset.range_orderEmbOfFin] using hp
      exact hp'
    rcases he_mem with ⟨i, rfl⟩
    have hle_e1 : e i ≤ e 1 := e.monotone (by fin_cases i <;> decide)
    have hprod_eq : ∏ q ∈ m.primeFactors, q = e 0 * e 1 := by
      rw [← Finset.prod_coe_sort m.primeFactors]
      have hbij : ∏ q : m.primeFactors, (q : ℕ) = ∏ r : Fin 2, e r := by
        symm
        refine Finset.prod_bij (fun r _ => ⟨e r, Finset.orderEmbOfFin_mem m.primeFactors hcard r⟩)
          (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
        · intro a _ b _ h; exact e.injective (congr_arg Subtype.val h)
        · intro ⟨q, hq⟩ _
          have hq' : q ∈ Set.range e := by simpa [e, Finset.range_orderEmbOfFin] using hq
          rcases hq' with ⟨r, hr⟩
          exact ⟨r, Finset.mem_univ _, Subtype.ext hr⟩
      rw [hbij, Fin.prod_univ_two]
    have hprod_le : e 0 * e 1 ≤ m := by
      rw [← hprod_eq]
      exact Nat.le_of_dvd hm0 (Nat.prod_primeFactors_dvd m)
    have h2 : 2 * e 1 ≤ e 0 * e 1 := Nat.mul_le_mul_right (e 1) he0
    have he1_lt : e 1 < 16 := by omega
    have hpi : (e i).Prime := Nat.prime_of_mem_primeFactors
      (Finset.orderEmbOfFin_mem m.primeFactors hcard i)
    exact (mem_primesLT16 (lt_of_le_of_lt hle_e1 he1_lt)).mp hpi
  have hps_prime : ∀ p ∈ ([2, 3, 5, 7, 11, 13] : List ℕ), p.Prime := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hlen : ([2, 3, 5, 7, 11, 13].filter (fun p => m % p == 0)).length = 2 := by
    rw [← card_primeFactors_eq_filter_length hm0 _ (by decide) hps_prime hsub]
    exact hcard
  have hdec : ∀ x ∈ List.range 31, 6 ≤ x →
      ([2, 3, 5, 7, 11, 13].filter (fun p => x % p == 0)).length = 2 →
      x ∈ [6, 10, 12, 14, 15, 18, 20, 21, 22, 24, 26, 28] := by decide
  exact hdec m (List.mem_range.mpr hm31) hm6 hlen

private theorem j1_classify {m : ℕ} (hm0 : 0 < m) (hm13 : m < 13)
    (hcard : m.primeFactors.card = 1) :
    m ∈ [2, 3, 4, 5, 7, 8, 9, 11] := by
  have hm2 : 2 ≤ m := by
    calc 2 = primorial 1 := primorial_one.symm
      _ = primorial m.primeFactors.card := by rw [hcard]
      _ ≤ m := primorial_card_le_self hm0
  have hsub : ∀ p ∈ m.primeFactors, p ∈ [2, 3, 5, 7, 11] := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hle : p ≤ m := Nat.le_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hp)
    exact (mem_primesLT13 (lt_of_le_of_lt hle hm13)).mp hpr
  have hps_prime : ∀ p ∈ ([2, 3, 5, 7, 11] : List ℕ), p.Prime := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hlen : ([2, 3, 5, 7, 11].filter (fun p => m % p == 0)).length = 1 := by
    rw [← card_primeFactors_eq_filter_length hm0 _ (by decide) hps_prime hsub]
    exact hcard
  have hdec : ∀ x ∈ List.range 13, 2 ≤ x →
      ([2, 3, 5, 7, 11].filter (fun p => x % p == 0)).length = 1 →
      x ∈ [2, 3, 4, 5, 7, 8, 9, 11] := by decide
  exact hdec m (List.mem_range.mpr hm13) hm2 hlen

private def j3_m30_c0 : List (ℕ × ℕ) := [(2, 2), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)]
private theorem j3_m30_c0_ok {k : ℕ} (hk : 19 < nthPrime k) :
    ∀ x ∈ j3_m30_c0, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ 30 := by
  intro x hx
  simp only [j3_m30_c0, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by norm_num, lt_of_le_of_lt (by norm_num) hk, by norm_num⟩
private theorem j3_m30_c0_bound :
    (2161 : ℚ) / 1000 ≤ (j3_m30_c0.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod := by
  dsimp only [j3_m30_c0, List.map, List.prod_cons, List.prod_nil]
  norm_num

private def j3_m30_c1 : List (ℕ × ℕ) := [(23, 1), (29, 1)]
private theorem j3_m30_c1_ok {k : ℕ} (hk : 29 < nthPrime k) :
    ∀ x ∈ j3_m30_c1, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ 30 := by
  intro x hx
  simp only [j3_m30_c1, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;>
    refine ⟨by norm_num, lt_of_le_of_lt (by norm_num) hk, by norm_num⟩
private theorem j3_m30_c1_bound :
    (1079 : ℚ) / 1000 ≤ (j3_m30_c1.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod := by
  dsimp only [j3_m30_c1, List.map, List.prod_cons, List.prod_nil]
  norm_num

private def j3_m30_ps : List (ℕ × ℕ) := j3_m30_c0 ++ j3_m30_c1
private theorem j3_m30_nodup : (j3_m30_ps.map Prod.fst).Nodup := by decide
private theorem j3_m30_ok {k : ℕ} (hk : 29 < nthPrime k) :
    ∀ x ∈ j3_m30_ps, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ 30 := by
  intro x hx
  dsimp only [j3_m30_ps] at hx
  simp only [List.mem_append] at hx
  rcases hx with h | h
  · exact j3_m30_c0_ok (lt_of_le_of_lt (by norm_num) hk) x h
  · exact j3_m30_c1_ok (lt_of_le_of_lt (by norm_num) hk) x h
private theorem j3_m30_sigmaStar_gt {k : ℕ} (hmlt : 30 < nthPrime k)
    (hk : 29 < nthPrime k) :
    (2 : ℚ) < (sigmaStar (30 * primorial k) : ℚ) / (30 * primorial k : ℕ) := by
  have h1 : (2 : ℚ) < (j3_m30_ps.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod := by
    have hb0 := j3_m30_c0_bound
    have hb1 := prod_append_ge hb0 j3_m30_c1_bound (by norm_num) (by norm_num)
    have hfin : (2 : ℚ) < (2331719 : ℚ) / 1000000 := by norm_num
    dsimp only [j3_m30_ps]
    linarith [hb1]
  have h2 := prod_pairs_le_sigmaStar_div (by norm_num : 0 < 30) hmlt j3_m30_ps j3_m30_nodup (j3_m30_ok hk)
  exact lt_of_lt_of_le h1 h2

private def j3_m42_c0 : List (ℕ × ℕ) := [(2, 2), (3, 2), (5, 1), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1)]
private theorem j3_m42_c0_ok {k : ℕ} (hk : 19 < nthPrime k) :
    ∀ x ∈ j3_m42_c0, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ 42 := by
  intro x hx
  simp only [j3_m42_c0, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by norm_num, lt_of_le_of_lt (by norm_num) hk, by norm_num⟩
private theorem j3_m42_c0_bound :
    (2226 : ℚ) / 1000 ≤ (j3_m42_c0.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod := by
  dsimp only [j3_m42_c0, List.map, List.prod_cons, List.prod_nil]
  norm_num

private def j3_m42_c1 : List (ℕ × ℕ) := [(23, 1), (29, 1), (31, 1), (37, 1), (41, 1)]
private theorem j3_m42_c1_ok {k : ℕ} (hk : 41 < nthPrime k) :
    ∀ x ∈ j3_m42_c1, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ 42 := by
  intro x hx
  simp only [j3_m42_c1, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by norm_num, lt_of_le_of_lt (by norm_num) hk, by norm_num⟩
private theorem j3_m42_c1_bound :
    (1172 : ℚ) / 1000 ≤ (j3_m42_c1.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod := by
  dsimp only [j3_m42_c1, List.map, List.prod_cons, List.prod_nil]
  norm_num

private def j3_m42_ps : List (ℕ × ℕ) := j3_m42_c0 ++ j3_m42_c1
private theorem j3_m42_nodup : (j3_m42_ps.map Prod.fst).Nodup := by decide
private theorem j3_m42_ok {k : ℕ} (hk : 41 < nthPrime k) :
    ∀ x ∈ j3_m42_ps, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ 42 := by
  intro x hx
  dsimp only [j3_m42_ps] at hx
  simp only [List.mem_append] at hx
  rcases hx with h | h
  · exact j3_m42_c0_ok (lt_of_le_of_lt (by norm_num) hk) x h
  · exact j3_m42_c1_ok (lt_of_le_of_lt (by norm_num) hk) x h
private theorem j3_m42_sigmaStar_gt {k : ℕ} (hmlt : 42 < nthPrime k)
    (hk : 41 < nthPrime k) :
    (2 : ℚ) < (sigmaStar (42 * primorial k) : ℚ) / (42 * primorial k : ℕ) := by
  have h1 : (2 : ℚ) < (j3_m42_ps.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod := by
    have hb0 := j3_m42_c0_bound
    have hb1 := prod_append_ge hb0 j3_m42_c1_bound (by norm_num) (by norm_num)
    have hfin : (2 : ℚ) < (326109 : ℚ) / 125000 := by norm_num
    dsimp only [j3_m42_ps]
    linarith [hb1]
  have h2 := prod_pairs_le_sigmaStar_div (by norm_num : 0 < 42) hmlt j3_m42_ps j3_m42_nodup (j3_m42_ok hk)
  exact lt_of_lt_of_le h1 h2

private def j3_m60_c0 : List (ℕ × ℕ) := [(2, 3), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)]
private theorem j3_m60_c0_ok {k : ℕ} (hk : 19 < nthPrime k) :
    ∀ x ∈ j3_m60_c0, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ 60 := by
  intro x hx
  simp only [j3_m60_c0, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by norm_num, lt_of_le_of_lt (by norm_num) hk, by norm_num⟩
private theorem j3_m60_c0_bound :
    (1945 : ℚ) / 1000 ≤ (j3_m60_c0.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod := by
  dsimp only [j3_m60_c0, List.map, List.prod_cons, List.prod_nil]
  norm_num

private def j3_m60_c1 : List (ℕ × ℕ) := [(23, 1), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1)]
private theorem j3_m60_c1_ok {k : ℕ} (hk : 53 < nthPrime k) :
    ∀ x ∈ j3_m60_c1, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ 60 := by
  intro x hx
  simp only [j3_m60_c1, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by norm_num, lt_of_le_of_lt (by norm_num) hk, by norm_num⟩
private theorem j3_m60_c1_bound :
    (1248 : ℚ) / 1000 ≤ (j3_m60_c1.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod := by
  dsimp only [j3_m60_c1, List.map, List.prod_cons, List.prod_nil]
  norm_num

private def j3_m60_c2 : List (ℕ × ℕ) := [(59, 1)]
private theorem j3_m60_c2_ok {k : ℕ} (hk : 59 < nthPrime k) :
    ∀ x ∈ j3_m60_c2, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ 60 := by
  intro x hx
  simp only [j3_m60_c2, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact ⟨by norm_num, lt_of_le_of_lt (by norm_num) hk, by norm_num⟩
private theorem j3_m60_c2_bound :
    (1016 : ℚ) / 1000 ≤ (j3_m60_c2.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod := by
  dsimp only [j3_m60_c2, List.map, List.prod_cons, List.prod_nil]
  norm_num

private def j3_m60_ps : List (ℕ × ℕ) := j3_m60_c0 ++ j3_m60_c1 ++ j3_m60_c2
private theorem j3_m60_nodup : (j3_m60_ps.map Prod.fst).Nodup := by decide
private theorem j3_m60_ok {k : ℕ} (hk : 59 < nthPrime k) :
    ∀ x ∈ j3_m60_ps, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ 60 := by
  intro x hx
  dsimp only [j3_m60_ps] at hx
  simp only [List.mem_append, or_assoc] at hx
  rcases hx with h | h | h
  · exact j3_m60_c0_ok (lt_of_le_of_lt (by norm_num) hk) x h
  · exact j3_m60_c1_ok (lt_of_le_of_lt (by norm_num) hk) x h
  · exact j3_m60_c2_ok (lt_of_le_of_lt (by norm_num) hk) x h
private theorem j3_m60_sigmaStar_gt {k : ℕ} (hmlt : 60 < nthPrime k)
    (hk : 59 < nthPrime k) :
    (2 : ℚ) < (sigmaStar (60 * primorial k) : ℚ) / (60 * primorial k : ℕ) := by
  have h1 : (2 : ℚ) < (j3_m60_ps.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod := by
    have hb0 := j3_m60_c0_bound
    have hb1 := prod_append_ge hb0 j3_m60_c1_bound (by norm_num) (by norm_num)
    have hb2 := prod_append_ge hb1 j3_m60_c2_bound (by norm_num) (by norm_num)
    have hfin : (2 : ℚ) < (1926717 : ℚ) / 781250 := by norm_num
    dsimp only [j3_m60_ps]
    linarith [hb2]
  have h2 := prod_pairs_le_sigmaStar_div (by norm_num : 0 < 60) hmlt j3_m60_ps j3_m60_nodup (j3_m60_ok hk)
  exact lt_of_lt_of_le h1 h2

private def j3_m66_c0 : List (ℕ × ℕ) := [(2, 2), (3, 2), (5, 1), (7, 1), (11, 2), (13, 1), (17, 1), (19, 1)]
private theorem j3_m66_c0_ok {k : ℕ} (hk : 19 < nthPrime k) :
    ∀ x ∈ j3_m66_c0, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ 66 := by
  intro x hx
  simp only [j3_m66_c0, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by norm_num, lt_of_le_of_lt (by norm_num) hk, by norm_num⟩
private theorem j3_m66_c0_bound :
    (2305 : ℚ) / 1000 ≤ (j3_m66_c0.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod := by
  dsimp only [j3_m66_c0, List.map, List.prod_cons, List.prod_nil]
  norm_num

private def j3_m66_c1 : List (ℕ × ℕ) := [(23, 1), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1)]
private theorem j3_m66_c1_ok {k : ℕ} (hk : 53 < nthPrime k) :
    ∀ x ∈ j3_m66_c1, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ 66 := by
  intro x hx
  simp only [j3_m66_c1, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by norm_num, lt_of_le_of_lt (by norm_num) hk, by norm_num⟩
private theorem j3_m66_c1_bound :
    (1248 : ℚ) / 1000 ≤ (j3_m66_c1.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod := by
  dsimp only [j3_m66_c1, List.map, List.prod_cons, List.prod_nil]
  norm_num

private def j3_m66_c2 : List (ℕ × ℕ) := [(59, 1), (61, 1)]
private theorem j3_m66_c2_ok {k : ℕ} (hk : 61 < nthPrime k) :
    ∀ x ∈ j3_m66_c2, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ 66 := by
  intro x hx
  simp only [j3_m66_c2, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;>
    refine ⟨by norm_num, lt_of_le_of_lt (by norm_num) hk, by norm_num⟩
private theorem j3_m66_c2_bound :
    (1033 : ℚ) / 1000 ≤ (j3_m66_c2.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod := by
  dsimp only [j3_m66_c2, List.map, List.prod_cons, List.prod_nil]
  norm_num

private def j3_m66_ps : List (ℕ × ℕ) := j3_m66_c0 ++ j3_m66_c1 ++ j3_m66_c2
private theorem j3_m66_nodup : (j3_m66_ps.map Prod.fst).Nodup := by decide
private theorem j3_m66_ok {k : ℕ} (hk : 61 < nthPrime k) :
    ∀ x ∈ j3_m66_ps, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ 66 := by
  intro x hx
  dsimp only [j3_m66_ps] at hx
  simp only [List.mem_append, or_assoc] at hx
  rcases hx with h | h | h
  · exact j3_m66_c0_ok (lt_of_le_of_lt (by norm_num) hk) x h
  · exact j3_m66_c1_ok (lt_of_le_of_lt (by norm_num) hk) x h
  · exact j3_m66_c2_ok (lt_of_le_of_lt (by norm_num) hk) x h
private theorem j3_m66_sigmaStar_gt {k : ℕ} (hmlt : 66 < nthPrime k)
    (hk : 61 < nthPrime k) :
    (2 : ℚ) < (sigmaStar (66 * primorial k) : ℚ) / (66 * primorial k : ℕ) := by
  have h1 : (2 : ℚ) < (j3_m66_ps.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod := by
    have hb0 := j3_m66_c0_bound
    have hb1 := prod_append_ge hb0 j3_m66_c1_bound (by norm_num) (by norm_num)
    have hb2 := prod_append_ge hb1 j3_m66_c2_bound (by norm_num) (by norm_num)
    have hfin : (2 : ℚ) < (18572307 : ℚ) / 6250000 := by norm_num
    dsimp only [j3_m66_ps]
    linarith [hb2]
  have h2 := prod_pairs_le_sigmaStar_div (by norm_num : 0 < 66) hmlt j3_m66_ps j3_m66_nodup (j3_m66_ok hk)
  exact lt_of_lt_of_le h1 h2

private def j3_m70_c0 : List (ℕ × ℕ) := [(2, 2), (3, 1), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1)]
private theorem j3_m70_c0_ok {k : ℕ} (hk : 19 < nthPrime k) :
    ∀ x ∈ j3_m70_c0, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ 70 := by
  intro x hx
  simp only [j3_m70_c0, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by norm_num, lt_of_le_of_lt (by norm_num) hk, by norm_num⟩
private theorem j3_m70_c0_bound :
    (2315 : ℚ) / 1000 ≤ (j3_m70_c0.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod := by
  dsimp only [j3_m70_c0, List.map, List.prod_cons, List.prod_nil]
  norm_num

private def j3_m70_c1 : List (ℕ × ℕ) := [(23, 1), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1)]
private theorem j3_m70_c1_ok {k : ℕ} (hk : 53 < nthPrime k) :
    ∀ x ∈ j3_m70_c1, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ 70 := by
  intro x hx
  simp only [j3_m70_c1, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by norm_num, lt_of_le_of_lt (by norm_num) hk, by norm_num⟩
private theorem j3_m70_c1_bound :
    (1248 : ℚ) / 1000 ≤ (j3_m70_c1.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod := by
  dsimp only [j3_m70_c1, List.map, List.prod_cons, List.prod_nil]
  norm_num

private def j3_m70_c2 : List (ℕ × ℕ) := [(59, 1), (61, 1), (67, 1)]
private theorem j3_m70_c2_ok {k : ℕ} (hk : 67 < nthPrime k) :
    ∀ x ∈ j3_m70_c2, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ 70 := by
  intro x hx
  simp only [j3_m70_c2, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;>
    refine ⟨by norm_num, lt_of_le_of_lt (by norm_num) hk, by norm_num⟩
private theorem j3_m70_c2_bound :
    (1049 : ℚ) / 1000 ≤ (j3_m70_c2.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod := by
  dsimp only [j3_m70_c2, List.map, List.prod_cons, List.prod_nil]
  norm_num

private def j3_m70_ps : List (ℕ × ℕ) := j3_m70_c0 ++ j3_m70_c1 ++ j3_m70_c2
private theorem j3_m70_nodup : (j3_m70_ps.map Prod.fst).Nodup := by decide
private theorem j3_m70_ok {k : ℕ} (hk : 67 < nthPrime k) :
    ∀ x ∈ j3_m70_ps, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ 70 := by
  intro x hx
  dsimp only [j3_m70_ps] at hx
  simp only [List.mem_append, or_assoc] at hx
  rcases hx with h | h | h
  · exact j3_m70_c0_ok (lt_of_le_of_lt (by norm_num) hk) x h
  · exact j3_m70_c1_ok (lt_of_le_of_lt (by norm_num) hk) x h
  · exact j3_m70_c2_ok (lt_of_le_of_lt (by norm_num) hk) x h
private theorem j3_m70_sigmaStar_gt {k : ℕ} (hmlt : 70 < nthPrime k)
    (hk : 67 < nthPrime k) :
    (2 : ℚ) < (sigmaStar (70 * primorial k) : ℚ) / (70 * primorial k : ℕ) := by
  have h1 : (2 : ℚ) < (j3_m70_ps.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod := by
    have hb0 := j3_m70_c0_bound
    have hb1 := prod_append_ge hb0 j3_m70_c1_bound (by norm_num) (by norm_num)
    have hb2 := prod_append_ge hb1 j3_m70_c2_bound (by norm_num) (by norm_num)
    have hfin : (2 : ℚ) < (18941793 : ℚ) / 6250000 := by norm_num
    dsimp only [j3_m70_ps]
    linarith [hb2]
  have h2 := prod_pairs_le_sigmaStar_div (by norm_num : 0 < 70) hmlt j3_m70_ps j3_m70_nodup (j3_m70_ok hk)
  exact lt_of_lt_of_le h1 h2

private def j2_hi_m6_c0 : List (ℕ × ℕ) := [(2, 2), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1)]
private theorem j2_hi_m6_c0_ok {k : ℕ} (hk : 13 < nthPrime k) :
    ∀ x ∈ j2_hi_m6_c0, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ 6 := by
  intro x hx
  simp only [j2_hi_m6_c0, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by norm_num, lt_of_le_of_lt (by norm_num) hk, by norm_num⟩
private theorem j2_hi_m6_c0_bound :
    (2237 : ℚ) / 1000 ≤ (j2_hi_m6_c0.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod := by
  dsimp only [j2_hi_m6_c0, List.map, List.prod_cons, List.prod_nil]
  norm_num

private def j2_hi_m6_ps : List (ℕ × ℕ) := j2_hi_m6_c0
private theorem j2_hi_m6_nodup : (j2_hi_m6_ps.map Prod.fst).Nodup := by decide
private theorem j2_hi_m6_ok {k : ℕ} (hk : 13 < nthPrime k) :
    ∀ x ∈ j2_hi_m6_ps, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ 6 := by
  exact j2_hi_m6_c0_ok hk
private theorem j2_hi_m6_sigmaStar_gt {k : ℕ} (hmlt : 6 < nthPrime k)
    (hk : 13 < nthPrime k) :
    (2 : ℚ) < (sigmaStar (6 * primorial k) : ℚ) / (6 * primorial k : ℕ) := by
  have h1 : (2 : ℚ) < (j2_hi_m6_ps.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod := by
    have hb := j2_hi_m6_c0_bound
    have hfin : (2 : ℚ) < (2237 : ℚ) / 1000 := by norm_num
    dsimp only [j2_hi_m6_ps]
    exact lt_of_lt_of_le hfin hb
  have h2 := prod_pairs_le_sigmaStar_div (by norm_num : 0 < 6) hmlt j2_hi_m6_ps j2_hi_m6_nodup (j2_hi_m6_ok hk)
  exact lt_of_lt_of_le h1 h2

private def j2_hi_m10_c0 : List (ℕ × ℕ) := [(2, 2), (3, 1), (5, 2), (7, 1), (11, 1), (13, 1)]
private theorem j2_hi_m10_c0_ok {k : ℕ} (hk : 13 < nthPrime k) :
    ∀ x ∈ j2_hi_m10_c0, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ 10 := by
  intro x hx
  simp only [j2_hi_m10_c0, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by norm_num, lt_of_le_of_lt (by norm_num) hk, by norm_num⟩
private theorem j2_hi_m10_c0_bound :
    (2327 : ℚ) / 1000 ≤ (j2_hi_m10_c0.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod := by
  dsimp only [j2_hi_m10_c0, List.map, List.prod_cons, List.prod_nil]
  norm_num

private def j2_hi_m10_ps : List (ℕ × ℕ) := j2_hi_m10_c0
private theorem j2_hi_m10_nodup : (j2_hi_m10_ps.map Prod.fst).Nodup := by decide
private theorem j2_hi_m10_ok {k : ℕ} (hk : 13 < nthPrime k) :
    ∀ x ∈ j2_hi_m10_ps, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ 10 := by
  exact j2_hi_m10_c0_ok hk
private theorem j2_hi_m10_sigmaStar_gt {k : ℕ} (hmlt : 10 < nthPrime k)
    (hk : 13 < nthPrime k) :
    (2 : ℚ) < (sigmaStar (10 * primorial k) : ℚ) / (10 * primorial k : ℕ) := by
  have h1 : (2 : ℚ) < (j2_hi_m10_ps.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod := by
    have hb := j2_hi_m10_c0_bound
    have hfin : (2 : ℚ) < (2327 : ℚ) / 1000 := by norm_num
    dsimp only [j2_hi_m10_ps]
    exact lt_of_lt_of_le hfin hb
  have h2 := prod_pairs_le_sigmaStar_div (by norm_num : 0 < 10) hmlt j2_hi_m10_ps j2_hi_m10_nodup (j2_hi_m10_ok hk)
  exact lt_of_lt_of_le h1 h2

private def j2_hi_m12_c0 : List (ℕ × ℕ) := [(2, 3), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1)]
private theorem j2_hi_m12_c0_ok {k : ℕ} (hk : 13 < nthPrime k) :
    ∀ x ∈ j2_hi_m12_c0, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ 12 := by
  intro x hx
  simp only [j2_hi_m12_c0, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by norm_num, lt_of_le_of_lt (by norm_num) hk, by norm_num⟩
private theorem j2_hi_m12_c0_bound :
    (2013 : ℚ) / 1000 ≤ (j2_hi_m12_c0.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod := by
  dsimp only [j2_hi_m12_c0, List.map, List.prod_cons, List.prod_nil]
  norm_num

private def j2_hi_m12_ps : List (ℕ × ℕ) := j2_hi_m12_c0
private theorem j2_hi_m12_nodup : (j2_hi_m12_ps.map Prod.fst).Nodup := by decide
private theorem j2_hi_m12_ok {k : ℕ} (hk : 13 < nthPrime k) :
    ∀ x ∈ j2_hi_m12_ps, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ 12 := by
  exact j2_hi_m12_c0_ok hk
private theorem j2_hi_m12_sigmaStar_gt {k : ℕ} (hmlt : 12 < nthPrime k)
    (hk : 13 < nthPrime k) :
    (2 : ℚ) < (sigmaStar (12 * primorial k) : ℚ) / (12 * primorial k : ℕ) := by
  have h1 : (2 : ℚ) < (j2_hi_m12_ps.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod := by
    have hb := j2_hi_m12_c0_bound
    have hfin : (2 : ℚ) < (2013 : ℚ) / 1000 := by norm_num
    dsimp only [j2_hi_m12_ps]
    exact lt_of_lt_of_le hfin hb
  have h2 := prod_pairs_le_sigmaStar_div (by norm_num : 0 < 12) hmlt j2_hi_m12_ps j2_hi_m12_nodup (j2_hi_m12_ok hk)
  exact lt_of_lt_of_le h1 h2

private def j2_hi_m14_c0 : List (ℕ × ℕ) := [(2, 2), (3, 1), (5, 1), (7, 2), (11, 1), (13, 1)]
private theorem j2_hi_m14_c0_ok {k : ℕ} (hk : 13 < nthPrime k) :
    ∀ x ∈ j2_hi_m14_c0, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ 14 := by
  intro x hx
  simp only [j2_hi_m14_c0, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by norm_num, lt_of_le_of_lt (by norm_num) hk, by norm_num⟩
private theorem j2_hi_m14_c0_bound :
    (2397 : ℚ) / 1000 ≤ (j2_hi_m14_c0.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod := by
  dsimp only [j2_hi_m14_c0, List.map, List.prod_cons, List.prod_nil]
  norm_num

private def j2_hi_m14_ps : List (ℕ × ℕ) := j2_hi_m14_c0
private theorem j2_hi_m14_nodup : (j2_hi_m14_ps.map Prod.fst).Nodup := by decide
private theorem j2_hi_m14_ok {k : ℕ} (hk : 13 < nthPrime k) :
    ∀ x ∈ j2_hi_m14_ps, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ 14 := by
  exact j2_hi_m14_c0_ok hk
private theorem j2_hi_m14_sigmaStar_gt {k : ℕ} (hmlt : 14 < nthPrime k)
    (hk : 13 < nthPrime k) :
    (2 : ℚ) < (sigmaStar (14 * primorial k) : ℚ) / (14 * primorial k : ℕ) := by
  have h1 : (2 : ℚ) < (j2_hi_m14_ps.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod := by
    have hb := j2_hi_m14_c0_bound
    have hfin : (2 : ℚ) < (2397 : ℚ) / 1000 := by norm_num
    dsimp only [j2_hi_m14_ps]
    exact lt_of_lt_of_le hfin hb
  have h2 := prod_pairs_le_sigmaStar_div (by norm_num : 0 < 14) hmlt j2_hi_m14_ps j2_hi_m14_nodup (j2_hi_m14_ok hk)
  exact lt_of_lt_of_le h1 h2

private def j2_hi_m15_c0 : List (ℕ × ℕ) := [(2, 1), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1)]
private theorem j2_hi_m15_c0_ok {k : ℕ} (hk : 13 < nthPrime k) :
    ∀ x ∈ j2_hi_m15_c0, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ 15 := by
  intro x hx
  simp only [j2_hi_m15_c0, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by norm_num, lt_of_le_of_lt (by norm_num) hk, by norm_num⟩
private theorem j2_hi_m15_c0_bound :
    (2327 : ℚ) / 1000 ≤ (j2_hi_m15_c0.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod := by
  dsimp only [j2_hi_m15_c0, List.map, List.prod_cons, List.prod_nil]
  norm_num

private def j2_hi_m15_ps : List (ℕ × ℕ) := j2_hi_m15_c0
private theorem j2_hi_m15_nodup : (j2_hi_m15_ps.map Prod.fst).Nodup := by decide
private theorem j2_hi_m15_ok {k : ℕ} (hk : 13 < nthPrime k) :
    ∀ x ∈ j2_hi_m15_ps, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ 15 := by
  exact j2_hi_m15_c0_ok hk
private theorem j2_hi_m15_sigmaStar_gt {k : ℕ} (hmlt : 15 < nthPrime k)
    (hk : 13 < nthPrime k) :
    (2 : ℚ) < (sigmaStar (15 * primorial k) : ℚ) / (15 * primorial k : ℕ) := by
  have h1 : (2 : ℚ) < (j2_hi_m15_ps.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod := by
    have hb := j2_hi_m15_c0_bound
    have hfin : (2 : ℚ) < (2327 : ℚ) / 1000 := by norm_num
    dsimp only [j2_hi_m15_ps]
    exact lt_of_lt_of_le hfin hb
  have h2 := prod_pairs_le_sigmaStar_div (by norm_num : 0 < 15) hmlt j2_hi_m15_ps j2_hi_m15_nodup (j2_hi_m15_ok hk)
  exact lt_of_lt_of_le h1 h2

private def j2_hi_m18_c0 : List (ℕ × ℕ) := [(2, 2), (3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1)]
private theorem j2_hi_m18_c0_ok {k : ℕ} (hk : 17 < nthPrime k) :
    ∀ x ∈ j2_hi_m18_c0, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ 18 := by
  intro x hx
  simp only [j2_hi_m18_c0, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by norm_num, lt_of_le_of_lt (by norm_num) hk, by norm_num⟩
private theorem j2_hi_m18_c0_bound :
    (2211 : ℚ) / 1000 ≤ (j2_hi_m18_c0.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod := by
  dsimp only [j2_hi_m18_c0, List.map, List.prod_cons, List.prod_nil]
  norm_num

private def j2_hi_m18_ps : List (ℕ × ℕ) := j2_hi_m18_c0
private theorem j2_hi_m18_nodup : (j2_hi_m18_ps.map Prod.fst).Nodup := by decide
private theorem j2_hi_m18_ok {k : ℕ} (hk : 17 < nthPrime k) :
    ∀ x ∈ j2_hi_m18_ps, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ 18 := by
  exact j2_hi_m18_c0_ok hk
private theorem j2_hi_m18_sigmaStar_gt {k : ℕ} (hmlt : 18 < nthPrime k)
    (hk : 17 < nthPrime k) :
    (2 : ℚ) < (sigmaStar (18 * primorial k) : ℚ) / (18 * primorial k : ℕ) := by
  have h1 : (2 : ℚ) < (j2_hi_m18_ps.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod := by
    have hb := j2_hi_m18_c0_bound
    have hfin : (2 : ℚ) < (2211 : ℚ) / 1000 := by norm_num
    dsimp only [j2_hi_m18_ps]
    exact lt_of_lt_of_le hfin hb
  have h2 := prod_pairs_le_sigmaStar_div (by norm_num : 0 < 18) hmlt j2_hi_m18_ps j2_hi_m18_nodup (j2_hi_m18_ok hk)
  exact lt_of_lt_of_le h1 h2

private def j2_hi_m20_c0 : List (ℕ × ℕ) := [(2, 3), (3, 1), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)]
private theorem j2_hi_m20_c0_ok {k : ℕ} (hk : 19 < nthPrime k) :
    ∀ x ∈ j2_hi_m20_c0, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ 20 := by
  intro x hx
  simp only [j2_hi_m20_c0, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by norm_num, lt_of_le_of_lt (by norm_num) hk, by norm_num⟩
private theorem j2_hi_m20_c0_bound :
    (2334 : ℚ) / 1000 ≤ (j2_hi_m20_c0.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod := by
  dsimp only [j2_hi_m20_c0, List.map, List.prod_cons, List.prod_nil]
  norm_num

private def j2_hi_m20_ps : List (ℕ × ℕ) := j2_hi_m20_c0
private theorem j2_hi_m20_nodup : (j2_hi_m20_ps.map Prod.fst).Nodup := by decide
private theorem j2_hi_m20_ok {k : ℕ} (hk : 19 < nthPrime k) :
    ∀ x ∈ j2_hi_m20_ps, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ 20 := by
  exact j2_hi_m20_c0_ok hk
private theorem j2_hi_m20_sigmaStar_gt {k : ℕ} (hmlt : 20 < nthPrime k)
    (hk : 19 < nthPrime k) :
    (2 : ℚ) < (sigmaStar (20 * primorial k) : ℚ) / (20 * primorial k : ℕ) := by
  have h1 : (2 : ℚ) < (j2_hi_m20_ps.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod := by
    have hb := j2_hi_m20_c0_bound
    have hfin : (2 : ℚ) < (2334 : ℚ) / 1000 := by norm_num
    dsimp only [j2_hi_m20_ps]
    exact lt_of_lt_of_le hfin hb
  have h2 := prod_pairs_le_sigmaStar_div (by norm_num : 0 < 20) hmlt j2_hi_m20_ps j2_hi_m20_nodup (j2_hi_m20_ok hk)
  exact lt_of_lt_of_le h1 h2

private def j2_hi_m21_c0 : List (ℕ × ℕ) := [(2, 1), (3, 2), (5, 1), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1)]
private theorem j2_hi_m21_c0_ok {k : ℕ} (hk : 19 < nthPrime k) :
    ∀ x ∈ j2_hi_m21_c0, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ 21 := by
  intro x hx
  simp only [j2_hi_m21_c0, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by norm_num, lt_of_le_of_lt (by norm_num) hk, by norm_num⟩
private theorem j2_hi_m21_c0_bound :
    (2672 : ℚ) / 1000 ≤ (j2_hi_m21_c0.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod := by
  dsimp only [j2_hi_m21_c0, List.map, List.prod_cons, List.prod_nil]
  norm_num

private def j2_hi_m21_ps : List (ℕ × ℕ) := j2_hi_m21_c0
private theorem j2_hi_m21_nodup : (j2_hi_m21_ps.map Prod.fst).Nodup := by decide
private theorem j2_hi_m21_ok {k : ℕ} (hk : 19 < nthPrime k) :
    ∀ x ∈ j2_hi_m21_ps, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ 21 := by
  exact j2_hi_m21_c0_ok hk
private theorem j2_hi_m21_sigmaStar_gt {k : ℕ} (hmlt : 21 < nthPrime k)
    (hk : 19 < nthPrime k) :
    (2 : ℚ) < (sigmaStar (21 * primorial k) : ℚ) / (21 * primorial k : ℕ) := by
  have h1 : (2 : ℚ) < (j2_hi_m21_ps.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod := by
    have hb := j2_hi_m21_c0_bound
    have hfin : (2 : ℚ) < (2672 : ℚ) / 1000 := by norm_num
    dsimp only [j2_hi_m21_ps]
    exact lt_of_lt_of_le hfin hb
  have h2 := prod_pairs_le_sigmaStar_div (by norm_num : 0 < 21) hmlt j2_hi_m21_ps j2_hi_m21_nodup (j2_hi_m21_ok hk)
  exact lt_of_lt_of_le h1 h2

private def j2_hi_m22_c0 : List (ℕ × ℕ) := [(2, 2), (3, 1), (5, 1), (7, 1), (11, 2), (13, 1), (17, 1), (19, 1)]
private theorem j2_hi_m22_c0_ok {k : ℕ} (hk : 19 < nthPrime k) :
    ∀ x ∈ j2_hi_m22_c0, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ 22 := by
  intro x hx
  simp only [j2_hi_m22_c0, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by norm_num, lt_of_le_of_lt (by norm_num) hk, by norm_num⟩
private theorem j2_hi_m22_c0_bound :
    (2766 : ℚ) / 1000 ≤ (j2_hi_m22_c0.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod := by
  dsimp only [j2_hi_m22_c0, List.map, List.prod_cons, List.prod_nil]
  norm_num

private def j2_hi_m22_ps : List (ℕ × ℕ) := j2_hi_m22_c0
private theorem j2_hi_m22_nodup : (j2_hi_m22_ps.map Prod.fst).Nodup := by decide
private theorem j2_hi_m22_ok {k : ℕ} (hk : 19 < nthPrime k) :
    ∀ x ∈ j2_hi_m22_ps, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ 22 := by
  exact j2_hi_m22_c0_ok hk
private theorem j2_hi_m22_sigmaStar_gt {k : ℕ} (hmlt : 22 < nthPrime k)
    (hk : 19 < nthPrime k) :
    (2 : ℚ) < (sigmaStar (22 * primorial k) : ℚ) / (22 * primorial k : ℕ) := by
  have h1 : (2 : ℚ) < (j2_hi_m22_ps.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod := by
    have hb := j2_hi_m22_c0_bound
    have hfin : (2 : ℚ) < (2766 : ℚ) / 1000 := by norm_num
    dsimp only [j2_hi_m22_ps]
    exact lt_of_lt_of_le hfin hb
  have h2 := prod_pairs_le_sigmaStar_div (by norm_num : 0 < 22) hmlt j2_hi_m22_ps j2_hi_m22_nodup (j2_hi_m22_ok hk)
  exact lt_of_lt_of_le h1 h2

private def j2_hi_m24_c0 : List (ℕ × ℕ) := [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)]
private theorem j2_hi_m24_c0_ok {k : ℕ} (hk : 19 < nthPrime k) :
    ∀ x ∈ j2_hi_m24_c0, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ 24 := by
  intro x hx
  simp only [j2_hi_m24_c0, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by norm_num, lt_of_le_of_lt (by norm_num) hk, by norm_num⟩
private theorem j2_hi_m24_c0_bound :
    (2119 : ℚ) / 1000 ≤ (j2_hi_m24_c0.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod := by
  dsimp only [j2_hi_m24_c0, List.map, List.prod_cons, List.prod_nil]
  norm_num

private def j2_hi_m24_c1 : List (ℕ × ℕ) := [(23, 1)]
private theorem j2_hi_m24_c1_ok {k : ℕ} (hk : 23 < nthPrime k) :
    ∀ x ∈ j2_hi_m24_c1, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ 24 := by
  intro x hx
  simp only [j2_hi_m24_c1, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact ⟨by norm_num, lt_of_le_of_lt (by norm_num) hk, by norm_num⟩
private theorem j2_hi_m24_c1_bound :
    (1043 : ℚ) / 1000 ≤ (j2_hi_m24_c1.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod := by
  dsimp only [j2_hi_m24_c1, List.map, List.prod_cons, List.prod_nil]
  norm_num

private def j2_hi_m24_ps : List (ℕ × ℕ) := j2_hi_m24_c0 ++ j2_hi_m24_c1
private theorem j2_hi_m24_nodup : (j2_hi_m24_ps.map Prod.fst).Nodup := by decide
private theorem j2_hi_m24_ok {k : ℕ} (hk : 23 < nthPrime k) :
    ∀ x ∈ j2_hi_m24_ps, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ 24 := by
  intro x hx
  dsimp only [j2_hi_m24_ps] at hx
  simp only [List.mem_append] at hx
  rcases hx with h | h
  · exact j2_hi_m24_c0_ok (lt_of_le_of_lt (by norm_num) hk) x h
  · exact j2_hi_m24_c1_ok (lt_of_le_of_lt (by norm_num) hk) x h
private theorem j2_hi_m24_sigmaStar_gt {k : ℕ} (hmlt : 24 < nthPrime k)
    (hk : 23 < nthPrime k) :
    (2 : ℚ) < (sigmaStar (24 * primorial k) : ℚ) / (24 * primorial k : ℕ) := by
  have h1 : (2 : ℚ) < (j2_hi_m24_ps.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod := by
    have hb0 := j2_hi_m24_c0_bound
    have hb1 := prod_append_ge hb0 j2_hi_m24_c1_bound (by norm_num) (by norm_num)
    have hfin : (2 : ℚ) < (2210117 : ℚ) / 1000000 := by norm_num
    dsimp only [j2_hi_m24_ps]
    linarith [hb1]
  have h2 := prod_pairs_le_sigmaStar_div (by norm_num : 0 < 24) hmlt j2_hi_m24_ps j2_hi_m24_nodup (j2_hi_m24_ok hk)
  exact lt_of_lt_of_le h1 h2

private def j2_hi_m26_c0 : List (ℕ × ℕ) := [(2, 2), (3, 1), (5, 1), (7, 1), (11, 1), (13, 2), (17, 1), (19, 1)]
private theorem j2_hi_m26_c0_ok {k : ℕ} (hk : 19 < nthPrime k) :
    ∀ x ∈ j2_hi_m26_c0, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ 26 := by
  intro x hx
  simp only [j2_hi_m26_c0, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by norm_num, lt_of_le_of_lt (by norm_num) hk, by norm_num⟩
private theorem j2_hi_m26_c0_bound :
    (2795 : ℚ) / 1000 ≤ (j2_hi_m26_c0.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod := by
  dsimp only [j2_hi_m26_c0, List.map, List.prod_cons, List.prod_nil]
  norm_num

private def j2_hi_m26_c1 : List (ℕ × ℕ) := [(23, 1)]
private theorem j2_hi_m26_c1_ok {k : ℕ} (hk : 23 < nthPrime k) :
    ∀ x ∈ j2_hi_m26_c1, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ 26 := by
  intro x hx
  simp only [j2_hi_m26_c1, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact ⟨by norm_num, lt_of_le_of_lt (by norm_num) hk, by norm_num⟩
private theorem j2_hi_m26_c1_bound :
    (1043 : ℚ) / 1000 ≤ (j2_hi_m26_c1.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod := by
  dsimp only [j2_hi_m26_c1, List.map, List.prod_cons, List.prod_nil]
  norm_num

private def j2_hi_m26_ps : List (ℕ × ℕ) := j2_hi_m26_c0 ++ j2_hi_m26_c1
private theorem j2_hi_m26_nodup : (j2_hi_m26_ps.map Prod.fst).Nodup := by decide
private theorem j2_hi_m26_ok {k : ℕ} (hk : 23 < nthPrime k) :
    ∀ x ∈ j2_hi_m26_ps, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ 26 := by
  intro x hx
  dsimp only [j2_hi_m26_ps] at hx
  simp only [List.mem_append] at hx
  rcases hx with h | h
  · exact j2_hi_m26_c0_ok (lt_of_le_of_lt (by norm_num) hk) x h
  · exact j2_hi_m26_c1_ok (lt_of_le_of_lt (by norm_num) hk) x h
private theorem j2_hi_m26_sigmaStar_gt {k : ℕ} (hmlt : 26 < nthPrime k)
    (hk : 23 < nthPrime k) :
    (2 : ℚ) < (sigmaStar (26 * primorial k) : ℚ) / (26 * primorial k : ℕ) := by
  have h1 : (2 : ℚ) < (j2_hi_m26_ps.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod := by
    have hb0 := j2_hi_m26_c0_bound
    have hb1 := prod_append_ge hb0 j2_hi_m26_c1_bound (by norm_num) (by norm_num)
    have hfin : (2 : ℚ) < (583037 : ℚ) / 200000 := by norm_num
    dsimp only [j2_hi_m26_ps]
    linarith [hb1]
  have h2 := prod_pairs_le_sigmaStar_div (by norm_num : 0 < 26) hmlt j2_hi_m26_ps j2_hi_m26_nodup (j2_hi_m26_ok hk)
  exact lt_of_lt_of_le h1 h2

private def j2_hi_m28_c0 : List (ℕ × ℕ) := [(2, 3), (3, 1), (5, 1), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1)]
private theorem j2_hi_m28_c0_ok {k : ℕ} (hk : 19 < nthPrime k) :
    ∀ x ∈ j2_hi_m28_c0, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ 28 := by
  intro x hx
  simp only [j2_hi_m28_c0, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by norm_num, lt_of_le_of_lt (by norm_num) hk, by norm_num⟩
private theorem j2_hi_m28_c0_bound :
    (2405 : ℚ) / 1000 ≤ (j2_hi_m28_c0.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod := by
  dsimp only [j2_hi_m28_c0, List.map, List.prod_cons, List.prod_nil]
  norm_num

private def j2_hi_m28_c1 : List (ℕ × ℕ) := [(23, 1)]
private theorem j2_hi_m28_c1_ok {k : ℕ} (hk : 23 < nthPrime k) :
    ∀ x ∈ j2_hi_m28_c1, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ 28 := by
  intro x hx
  simp only [j2_hi_m28_c1, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact ⟨by norm_num, lt_of_le_of_lt (by norm_num) hk, by norm_num⟩
private theorem j2_hi_m28_c1_bound :
    (1043 : ℚ) / 1000 ≤ (j2_hi_m28_c1.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod := by
  dsimp only [j2_hi_m28_c1, List.map, List.prod_cons, List.prod_nil]
  norm_num

private def j2_hi_m28_ps : List (ℕ × ℕ) := j2_hi_m28_c0 ++ j2_hi_m28_c1
private theorem j2_hi_m28_nodup : (j2_hi_m28_ps.map Prod.fst).Nodup := by decide
private theorem j2_hi_m28_ok {k : ℕ} (hk : 23 < nthPrime k) :
    ∀ x ∈ j2_hi_m28_ps, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ 28 := by
  intro x hx
  dsimp only [j2_hi_m28_ps] at hx
  simp only [List.mem_append] at hx
  rcases hx with h | h
  · exact j2_hi_m28_c0_ok (lt_of_le_of_lt (by norm_num) hk) x h
  · exact j2_hi_m28_c1_ok (lt_of_le_of_lt (by norm_num) hk) x h
private theorem j2_hi_m28_sigmaStar_gt {k : ℕ} (hmlt : 28 < nthPrime k)
    (hk : 23 < nthPrime k) :
    (2 : ℚ) < (sigmaStar (28 * primorial k) : ℚ) / (28 * primorial k : ℕ) := by
  have h1 : (2 : ℚ) < (j2_hi_m28_ps.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod := by
    have hb0 := j2_hi_m28_c0_bound
    have hb1 := prod_append_ge hb0 j2_hi_m28_c1_bound (by norm_num) (by norm_num)
    have hfin : (2 : ℚ) < (501683 : ℚ) / 200000 := by norm_num
    dsimp only [j2_hi_m28_ps]
    linarith [hb1]
  have h2 := prod_pairs_le_sigmaStar_div (by norm_num : 0 < 28) hmlt j2_hi_m28_ps j2_hi_m28_nodup (j2_hi_m28_ok hk)
  exact lt_of_lt_of_le h1 h2

private theorem j2_lo_m6 {k : ℕ} (hmlt : 6 < nthPrime k) :
    (2 : ℚ) < (sigmaStar (6 * primorial k) : ℚ) / (6 * primorial k : ℕ) +
      (sigmaSqfree (6 * primorial k) : ℚ) / (6 * primorial k : ℕ) := by
  let ps : List (ℕ × ℕ) := [(2, 2), (3, 2), (5, 1)]
  let ls : List ℕ := [2, 3, 5]
  have hnd1 : (ps.map Prod.fst).Nodup := by decide
  have hnd2 : ls.Nodup := by decide
  have hok1 : ∀ x ∈ ps, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ 6 := by
    intro x hx
    dsimp only [ps] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;>
      refine ⟨by norm_num, lt_of_le_of_lt (by norm_num) hmlt, by norm_num⟩
  have hpr2 : ∀ p ∈ ls, p.Prime := by
    intro p hp
    dsimp only [ls] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  have hlt2 : ∀ p ∈ ls, p < nthPrime k := by
    intro p hp
    have hle : p ≤ 5 := by
      have : ∀ q ∈ ls, q ≤ 5 := by decide
      exact this p hp
    omega
  have hs1 := prod_pairs_le_sigmaStar_div (by norm_num : 0 < 6) hmlt ps hnd1 hok1
  have hs2 := prod_list_le_P hnd2 hpr2 hlt2
  have hsf : (ls.map fun p : ℕ => (1 : ℚ) + 1 / (p : ℚ)).prod / 6 ≤
      (sigmaSqfree (6 * primorial k) : ℚ) / (6 * primorial k : ℕ) := by
    rw [sigmaSqfree_div_primorial (by norm_num : 0 < 6) hmlt]
    exact div_le_div_of_nonneg_right hs2 (by norm_num)
  have hval : (2 : ℚ) < (ps.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod +
      (ls.map fun p : ℕ => (1 : ℚ) + 1 / (p : ℚ)).prod / 6 := by
    dsimp only [ps, ls, List.map, List.prod_cons, List.prod_nil]
    norm_num
  linarith

private theorem j2_lo_m10 {k : ℕ} (hmlt : 10 < nthPrime k) :
    (2 : ℚ) < (sigmaStar (10 * primorial k) : ℚ) / (10 * primorial k : ℕ) +
      (sigmaSqfree (10 * primorial k) : ℚ) / (10 * primorial k : ℕ) := by
  let ps : List (ℕ × ℕ) := [(2, 2), (3, 1), (5, 2), (7, 1)]
  let ls : List ℕ := [2, 3, 5, 7]
  have hnd1 : (ps.map Prod.fst).Nodup := by decide
  have hnd2 : ls.Nodup := by decide
  have hok1 : ∀ x ∈ ps, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ 10 := by
    intro x hx
    dsimp only [ps] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      refine ⟨by norm_num, lt_of_le_of_lt (by norm_num) hmlt, by norm_num⟩
  have hpr2 : ∀ p ∈ ls, p.Prime := by
    intro p hp
    dsimp only [ls] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have hlt2 : ∀ p ∈ ls, p < nthPrime k := by
    intro p hp
    have hle : p ≤ 7 := by
      have : ∀ q ∈ ls, q ≤ 7 := by decide
      exact this p hp
    omega
  have hs1 := prod_pairs_le_sigmaStar_div (by norm_num : 0 < 10) hmlt ps hnd1 hok1
  have hs2 := prod_list_le_P hnd2 hpr2 hlt2
  have hsf : (ls.map fun p : ℕ => (1 : ℚ) + 1 / (p : ℚ)).prod / 10 ≤
      (sigmaSqfree (10 * primorial k) : ℚ) / (10 * primorial k : ℕ) := by
    rw [sigmaSqfree_div_primorial (by norm_num : 0 < 10) hmlt]
    exact div_le_div_of_nonneg_right hs2 (by norm_num)
  have hval : (2 : ℚ) < (ps.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod +
      (ls.map fun p : ℕ => (1 : ℚ) + 1 / (p : ℚ)).prod / 10 := by
    dsimp only [ps, ls, List.map, List.prod_cons, List.prod_nil]
    norm_num
  linarith

private theorem j2_lo_m12 {k : ℕ} (hmlt : 12 < nthPrime k) :
    (2 : ℚ) < (sigmaStar (12 * primorial k) : ℚ) / (12 * primorial k : ℕ) +
      (sigmaSqfree (12 * primorial k) : ℚ) / (12 * primorial k : ℕ) := by
  let ps : List (ℕ × ℕ) := [(2, 3), (3, 2), (5, 1), (7, 1), (11, 1)]
  let ls : List ℕ := [2, 3, 5, 7, 11]
  have hnd1 : (ps.map Prod.fst).Nodup := by decide
  have hnd2 : ls.Nodup := by decide
  have hok1 : ∀ x ∈ ps, x.1.Prime ∧ x.1 < nthPrime k ∧ ¬ x.1 ^ x.2 ∣ 12 := by
    intro x hx
    dsimp only [ps] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨by norm_num, lt_of_le_of_lt (by norm_num) hmlt, by norm_num⟩
  have hpr2 : ∀ p ∈ ls, p.Prime := by
    intro p hp
    dsimp only [ls] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hlt2 : ∀ p ∈ ls, p < nthPrime k := by
    intro p hp
    have hle : p ≤ 11 := by
      have : ∀ q ∈ ls, q ≤ 11 := by decide
      exact this p hp
    omega
  have hs1 := prod_pairs_le_sigmaStar_div (by norm_num : 0 < 12) hmlt ps hnd1 hok1
  have hs2 := prod_list_le_P hnd2 hpr2 hlt2
  have hsf : (ls.map fun p : ℕ => (1 : ℚ) + 1 / (p : ℚ)).prod / 12 ≤
      (sigmaSqfree (12 * primorial k) : ℚ) / (12 * primorial k : ℕ) := by
    rw [sigmaSqfree_div_primorial (by norm_num : 0 < 12) hmlt]
    exact div_le_div_of_nonneg_right hs2 (by norm_num)
  have hval : (2 : ℚ) < (ps.map fun x => (1 : ℚ) + 1 / (x.1 : ℚ) ^ x.2).prod +
      (ls.map fun p : ℕ => (1 : ℚ) + 1 / (p : ℚ)).prod / 12 := by
    dsimp only [ps, ls, List.map, List.prod_cons, List.prod_nil]
    norm_num
  linarith

/-! ## 5. Helper for `j = 1` Prime Powers and `j = 0` (`m = 1`) -/

theorem sigmaStar_div_primorial_prime_pow {r a k : ℕ} (hr : r.Prime) (ha : 0 < a)
    (hlt : r ^ a < nthPrime k) :
    (sigmaStar (r ^ a * primorial k) : ℚ) / (r ^ a * primorial k : ℕ) =
      P k * ((1 + (1 : ℚ) / (r : ℚ) ^ (a + 1)) / (1 + (1 : ℚ) / (r : ℚ))) := by
  have hm0 : 0 < r ^ a := pow_pos hr.pos a
  rw [sigmaStar_div_primorial hm0 hlt]
  have hr_lt : r < nthPrime k :=
    lt_of_le_of_lt (Nat.le_self_pow ha.ne' r) hlt
  obtain ⟨i₀, hi₀, rfl⟩ := exists_nthPrime_lt_of_prime_lt hr hr_lt
  let f : ℕ → ℚ := fun i =>
    1 + (1 : ℚ) / ((nthPrime i : ℚ) ^ ((nthPrime i₀ ^ a).factorization (nthPrime i) + 1))
  let g : ℕ → ℚ := fun i => 1 + (1 : ℚ) / (nthPrime i : ℚ)
  have hsplit_f : ∏ i ∈ Finset.range k, f i =
      f i₀ * ∏ i ∈ (Finset.range k).erase i₀, f i :=
    (Finset.mul_prod_erase (Finset.range k) f (Finset.mem_range.mpr hi₀)).symm
  have hsplit_g : P k = g i₀ * ∏ i ∈ (Finset.range k).erase i₀, g i := by
    unfold P
    exact (Finset.mul_prod_erase (Finset.range k) g (Finset.mem_range.mpr hi₀)).symm
  have hrest : ∏ i ∈ (Finset.range k).erase i₀, f i =
      ∏ i ∈ (Finset.range k).erase i₀, g i := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : nthPrime i ≠ nthPrime i₀ := fun h =>
      (Finset.mem_erase.mp hi).1 (nthPrime_inj h)
    have hndvd : ¬ nthPrime i ∣ nthPrime i₀ ^ a := by
      intro hd
      have hd' := (nthPrime_prime i).dvd_of_dvd_pow hd
      exact hne ((Nat.prime_dvd_prime_iff_eq (nthPrime_prime i) hr).mp hd')
    have hfz : (nthPrime i₀ ^ a).factorization (nthPrime i) = 0 :=
      Nat.factorization_eq_zero_of_not_dvd hndvd
    simp only [f, g, hfz, zero_add, pow_one]
  have hf_i0 : f i₀ = 1 + (1 : ℚ) / (nthPrime i₀ : ℚ) ^ (a + 1) := by
    simp only [f, hr.factorization_pow, Finsupp.single_eq_same]
  have hg_pos : g i₀ ≠ 0 := by
    have : (0 : ℚ) < nthPrime i₀ := Nat.cast_pos.mpr hr.pos
    positivity
  rw [hsplit_f, hsplit_g, hrest, hf_i0]
  dsimp only [g]
  field_simp

theorem sigmaStar_div_primorial_one (k : ℕ) :
    (sigmaStar (1 * primorial k) : ℚ) / (1 * primorial k : ℕ) = P k := by
  have h1 : (0 : ℕ) < 1 := by omega
  have hlt : 1 < nthPrime k := (nthPrime_prime k).one_lt
  rw [sigmaStar_div_primorial h1 hlt]
  unfold P
  refine Finset.prod_congr rfl fun i _ => ?_
  simp

theorem sigmaSqfree_div_primorial_one (k : ℕ) :
    (sigmaSqfree (1 * primorial k) : ℚ) / (1 * primorial k : ℕ) = P k := by
  have hlt : 1 < nthPrime k := (nthPrime_prime k).one_lt
  rw [sigmaSqfree_div_primorial (by omega) hlt]
  simp

private theorem m_eq_one_of_primeFactors_empty {m : ℕ} (hm0 : 0 < m)
    (hcard : m.primeFactors.card = 0) : m = 1 := by
  have hempty : m.primeFactors = ∅ := Finset.card_eq_zero.mp hcard
  have h := Nat.prod_primeFactors_pow_factorization hm0.ne'
  rw [hempty, Finset.prod_empty] at h
  exact h

/-! ## 6. Complete Analysis of Reduced Numbers `n₀ = m * primorial k` -/

theorem reduced_unitary_abundant {m k : ℕ} (hm0 : 0 < m) (hm_lt : m < nthPrime k)
    (hq : 17 ≤ nthPrime k) :
    (2 : ℚ) < (sigmaStar (m * primorial k) : ℚ) / (m * primorial k : ℕ) := by
  have hk6 : 6 ≤ k := by
    rw [← nthPrime_six] at hq
    exact nthPrime_le_nthPrime.mp hq
  have h13 : 13 < nthPrime k := by omega
  by_cases hj7 : 7 ≤ m.primeFactors.card
  · exact two_lt_sigmaStar_div_of_seven_le hm0 hm_lt hj7
  · have hlt7 : m.primeFactors.card < 7 := by omega
    interval_cases hc : m.primeFactors.card
    · have hm1 : m = 1 := m_eq_one_of_primeFactors_empty hm0 hc
      subst hm1
      rw [sigmaStar_div_primorial_one k]
      have hP6 : P 6 ≤ P k := P_mono hk6
      rw [P_six] at hP6
      linarith
    · have hlt := P_div_P_lt_sigmaStar_div hm0 hm_lt (by omega)
      rw [hc, P_one] at hlt
      have hPk : (3 : ℚ) < P k := P_gt_three_of_gt_13 h13
      linarith
    · by_cases hk31 : 31 < nthPrime k
      · have hlt := P_div_P_lt_sigmaStar_div hm0 hm_lt (by omega)
        rw [hc, P_two] at hlt
        have hPk : (4 : ℚ) < P k := P_gt_four_of_gt_31 hk31
        linarith
      · have hm31 : m < 31 := by omega
        have hmem := j2_classify hm0 hm31 hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact j2_hi_m6_sigmaStar_gt hm_lt (by omega)
        · exact j2_hi_m10_sigmaStar_gt hm_lt (by omega)
        · exact j2_hi_m12_sigmaStar_gt hm_lt (by omega)
        · exact j2_hi_m14_sigmaStar_gt hm_lt (by omega)
        · exact j2_hi_m15_sigmaStar_gt hm_lt (by omega)
        · exact j2_hi_m18_sigmaStar_gt hm_lt (by omega)
        · exact j2_hi_m20_sigmaStar_gt hm_lt (by omega)
        · exact j2_hi_m21_sigmaStar_gt hm_lt (by omega)
        · exact j2_hi_m22_sigmaStar_gt hm_lt (by omega)
        · exact j2_hi_m24_sigmaStar_gt hm_lt (by omega)
        · exact j2_hi_m26_sigmaStar_gt hm_lt (by omega)
        · exact j2_hi_m28_sigmaStar_gt hm_lt (by omega)
    · by_cases hk73 : 73 < nthPrime k
      · have hlt := P_div_P_lt_sigmaStar_div hm0 hm_lt (by omega)
        rw [hc, P_three] at hlt
        have hPk : (24 : ℚ) / 5 < P k := P_gt_24_5_of_gt_73 hk73
        linarith
      · have hm73 : m < 73 := by omega
        have hmem := j3_classify hm0 hm73 hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl
        · exact j3_m30_sigmaStar_gt hm_lt (by omega)
        · exact j3_m42_sigmaStar_gt hm_lt (by omega)
        · exact j3_m60_sigmaStar_gt hm_lt (by omega)
        · exact j3_m66_sigmaStar_gt hm_lt (by omega)
        · exact j3_m70_sigmaStar_gt hm_lt (by omega)
    · have h149 : 149 < nthPrime k := by
        have hp4 : 210 ≤ m := by
          calc 210 = primorial 4 := primorial_four.symm
            _ = primorial m.primeFactors.card := by rw [hc]
            _ ≤ m := primorial_card_le_self hm0
        omega
      have hlt := P_div_P_lt_sigmaStar_div hm0 hm_lt (by omega)
      rw [hc, P_four] at hlt
      have hPk : (192 : ℚ) / 35 < P k := P_gt_192_35_of_gt_149 h149
      linarith
    · have h239 : 239 < nthPrime k := by
        have hp5 : 2310 ≤ m := by
          calc 2310 = primorial 5 := primorial_five.symm
            _ = primorial m.primeFactors.card := by rw [hc]
            _ ≤ m := primorial_card_le_self hm0
        omega
      have hlt := P_div_P_lt_sigmaStar_div hm0 hm_lt (by omega)
      rw [hc, P_five] at hlt
      have hPk : (2304 : ℚ) / 385 < P k := P_gt_2304_385_of_gt_239 h239
      linarith
    · have h379 : 379 < nthPrime k := by
        have hp6 : 30030 ≤ m := by
          calc 30030 = primorial 6 := primorial_six.symm
            _ = primorial m.primeFactors.card := by rw [hc]
            _ ≤ m := primorial_card_le_self hm0
        omega
      have hlt := P_div_P_lt_sigmaStar_div hm0 hm_lt (by omega)
      rw [hc, P_six] at hlt
      have hPk : (4608 : ℚ) / 715 < P k := P_gt_4608_715_of_gt_379 h379
      linarith


private theorem j1_small_cases {m k : ℕ} (hm_mem : m ∈ [2, 3, 4, 5, 7, 8, 9, 11])
    (hk_lt : k < 6) (hm_lt : m < nthPrime k) :
    (2 : ℚ) ≤ (sigmaStar (m * primorial k) : ℚ) / (m * primorial k : ℕ) +
        (sigmaSqfree (m * primorial k) : ℚ) / (m * primorial k : ℕ) ∧
      ((sigmaStar (m * primorial k) : ℚ) / (m * primorial k : ℕ) +
        (sigmaSqfree (m * primorial k) : ℚ) / (m * primorial k : ℕ) = 2 ↔
        (k = 1 ∧ m = 2) ∨ (k = 2 ∧ m = 4)) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_mem
  interval_cases k
  · rw [nthPrime_zero] at hm_lt
    rcases hm_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · rw [nthPrime_one] at hm_lt
    rcases hm_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try omega)
    have hs1 := sigmaStar_div_primorial_prime_pow (r := 2) (a := 1) (k := 1)
      (by norm_num) (by omega) (by rw [nthPrime_one]; norm_num)
    have hs2 := sigmaSqfree_div_primorial (m := 2) (k := 1)
      (by omega) (by rw [nthPrime_one]; norm_num)
    simp only [pow_one] at hs1
    rw [hs1, hs2, P_one]
    norm_num
  · rw [nthPrime_two] at hm_lt
    rcases hm_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try omega)
    · have hs1 := sigmaStar_div_primorial_prime_pow (r := 2) (a := 1) (k := 2)
        (by norm_num) (by omega) (by rw [nthPrime_two]; norm_num)
      have hs2 := sigmaSqfree_div_primorial (m := 2) (k := 2)
        (by omega) (by rw [nthPrime_two]; norm_num)
      simp only [pow_one] at hs1
      rw [hs1, hs2, P_two]
      constructor <;> norm_num
    · have hs1 := sigmaStar_div_primorial_prime_pow (r := 3) (a := 1) (k := 2)
        (by norm_num) (by omega) (by rw [nthPrime_two]; norm_num)
      have hs2 := sigmaSqfree_div_primorial (m := 3) (k := 2)
        (by omega) (by rw [nthPrime_two]; norm_num)
      simp only [pow_one] at hs1
      rw [hs1, hs2, P_two]
      constructor <;> norm_num
    · have hs1 := sigmaStar_div_primorial_prime_pow (r := 2) (a := 2) (k := 2)
        (by norm_num) (by omega) (by rw [nthPrime_two]; norm_num)
      have hs2 := sigmaSqfree_div_primorial (m := 4) (k := 2)
        (by omega) (by rw [nthPrime_two]; norm_num)
      have h4 : (2 : ℕ) ^ 2 = 4 := by norm_num
      rw [h4] at hs1
      rw [hs1, hs2, P_two]
      norm_num
  · rw [nthPrime_three] at hm_lt
    rcases hm_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try omega)
    · have hs1 := sigmaStar_div_primorial_prime_pow (r := 2) (a := 1) (k := 3)
        (by norm_num) (by omega) (by rw [nthPrime_three]; norm_num)
      have hs2 := sigmaSqfree_div_primorial (m := 2) (k := 3)
        (by omega) (by rw [nthPrime_three]; norm_num)
      simp only [pow_one] at hs1
      rw [hs1, hs2, P_three]
      constructor <;> norm_num
    · have hs1 := sigmaStar_div_primorial_prime_pow (r := 3) (a := 1) (k := 3)
        (by norm_num) (by omega) (by rw [nthPrime_three]; norm_num)
      have hs2 := sigmaSqfree_div_primorial (m := 3) (k := 3)
        (by omega) (by rw [nthPrime_three]; norm_num)
      simp only [pow_one] at hs1
      rw [hs1, hs2, P_three]
      constructor <;> norm_num
    · have hs1 := sigmaStar_div_primorial_prime_pow (r := 2) (a := 2) (k := 3)
        (by norm_num) (by omega) (by rw [nthPrime_three]; norm_num)
      have hs2 := sigmaSqfree_div_primorial (m := 4) (k := 3)
        (by omega) (by rw [nthPrime_three]; norm_num)
      have h4 : (2 : ℕ) ^ 2 = 4 := by norm_num
      rw [h4] at hs1
      rw [hs1, hs2, P_three]
      constructor <;> norm_num
    · have hs1 := sigmaStar_div_primorial_prime_pow (r := 5) (a := 1) (k := 3)
        (by norm_num) (by omega) (by rw [nthPrime_three]; norm_num)
      have hs2 := sigmaSqfree_div_primorial (m := 5) (k := 3)
        (by omega) (by rw [nthPrime_three]; norm_num)
      simp only [pow_one] at hs1
      rw [hs1, hs2, P_three]
      constructor <;> norm_num
  · rw [nthPrime_four] at hm_lt
    rcases hm_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try omega)
    · have hs1 := sigmaStar_div_primorial_prime_pow (r := 2) (a := 1) (k := 4)
        (by norm_num) (by omega) (by rw [nthPrime_four]; norm_num)
      have hs2 := sigmaSqfree_div_primorial (m := 2) (k := 4)
        (by omega) (by rw [nthPrime_four]; norm_num)
      simp only [pow_one] at hs1
      rw [hs1, hs2, P_four]
      constructor <;> norm_num
    · have hs1 := sigmaStar_div_primorial_prime_pow (r := 3) (a := 1) (k := 4)
        (by norm_num) (by omega) (by rw [nthPrime_four]; norm_num)
      have hs2 := sigmaSqfree_div_primorial (m := 3) (k := 4)
        (by omega) (by rw [nthPrime_four]; norm_num)
      simp only [pow_one] at hs1
      rw [hs1, hs2, P_four]
      constructor <;> norm_num
    · have hs1 := sigmaStar_div_primorial_prime_pow (r := 2) (a := 2) (k := 4)
        (by norm_num) (by omega) (by rw [nthPrime_four]; norm_num)
      have hs2 := sigmaSqfree_div_primorial (m := 4) (k := 4)
        (by omega) (by rw [nthPrime_four]; norm_num)
      have h4 : (2 : ℕ) ^ 2 = 4 := by norm_num
      rw [h4] at hs1
      rw [hs1, hs2, P_four]
      constructor <;> norm_num
    · have hs1 := sigmaStar_div_primorial_prime_pow (r := 5) (a := 1) (k := 4)
        (by norm_num) (by omega) (by rw [nthPrime_four]; norm_num)
      have hs2 := sigmaSqfree_div_primorial (m := 5) (k := 4)
        (by omega) (by rw [nthPrime_four]; norm_num)
      simp only [pow_one] at hs1
      rw [hs1, hs2, P_four]
      constructor <;> norm_num
    · have hs1 := sigmaStar_div_primorial_prime_pow (r := 7) (a := 1) (k := 4)
        (by norm_num) (by omega) (by rw [nthPrime_four]; norm_num)
      have hs2 := sigmaSqfree_div_primorial (m := 7) (k := 4)
        (by omega) (by rw [nthPrime_four]; norm_num)
      simp only [pow_one] at hs1
      rw [hs1, hs2, P_four]
      constructor <;> norm_num
    · have hs1 := sigmaStar_div_primorial_prime_pow (r := 2) (a := 3) (k := 4)
        (by norm_num) (by omega) (by rw [nthPrime_four]; norm_num)
      have hs2 := sigmaSqfree_div_primorial (m := 8) (k := 4)
        (by omega) (by rw [nthPrime_four]; norm_num)
      have h8 : (2 : ℕ) ^ 3 = 8 := by norm_num
      rw [h8] at hs1
      rw [hs1, hs2, P_four]
      constructor <;> norm_num
    · have hs1 := sigmaStar_div_primorial_prime_pow (r := 3) (a := 2) (k := 4)
        (by norm_num) (by omega) (by rw [nthPrime_four]; norm_num)
      have hs2 := sigmaSqfree_div_primorial (m := 9) (k := 4)
        (by omega) (by rw [nthPrime_four]; norm_num)
      have h9 : (3 : ℕ) ^ 2 = 9 := by norm_num
      rw [h9] at hs1
      rw [hs1, hs2, P_four]
      constructor <;> norm_num
  · rw [nthPrime_five] at hm_lt
    rcases hm_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hs1 := sigmaStar_div_primorial_prime_pow (r := 2) (a := 1) (k := 5)
        (by norm_num) (by omega) (by rw [nthPrime_five]; norm_num)
      have hs2 := sigmaSqfree_div_primorial (m := 2) (k := 5)
        (by omega) (by rw [nthPrime_five]; norm_num)
      simp only [pow_one] at hs1
      rw [hs1, hs2, P_five]
      constructor <;> norm_num
    · have hs1 := sigmaStar_div_primorial_prime_pow (r := 3) (a := 1) (k := 5)
        (by norm_num) (by omega) (by rw [nthPrime_five]; norm_num)
      have hs2 := sigmaSqfree_div_primorial (m := 3) (k := 5)
        (by omega) (by rw [nthPrime_five]; norm_num)
      simp only [pow_one] at hs1
      rw [hs1, hs2, P_five]
      constructor <;> norm_num
    · have hs1 := sigmaStar_div_primorial_prime_pow (r := 2) (a := 2) (k := 5)
        (by norm_num) (by omega) (by rw [nthPrime_five]; norm_num)
      have hs2 := sigmaSqfree_div_primorial (m := 4) (k := 5)
        (by omega) (by rw [nthPrime_five]; norm_num)
      have h4 : (2 : ℕ) ^ 2 = 4 := by norm_num
      rw [h4] at hs1
      rw [hs1, hs2, P_five]
      constructor <;> norm_num
    · have hs1 := sigmaStar_div_primorial_prime_pow (r := 5) (a := 1) (k := 5)
        (by norm_num) (by omega) (by rw [nthPrime_five]; norm_num)
      have hs2 := sigmaSqfree_div_primorial (m := 5) (k := 5)
        (by omega) (by rw [nthPrime_five]; norm_num)
      simp only [pow_one] at hs1
      rw [hs1, hs2, P_five]
      constructor <;> norm_num
    · have hs1 := sigmaStar_div_primorial_prime_pow (r := 7) (a := 1) (k := 5)
        (by norm_num) (by omega) (by rw [nthPrime_five]; norm_num)
      have hs2 := sigmaSqfree_div_primorial (m := 7) (k := 5)
        (by omega) (by rw [nthPrime_five]; norm_num)
      simp only [pow_one] at hs1
      rw [hs1, hs2, P_five]
      constructor <;> norm_num
    · have hs1 := sigmaStar_div_primorial_prime_pow (r := 2) (a := 3) (k := 5)
        (by norm_num) (by omega) (by rw [nthPrime_five]; norm_num)
      have hs2 := sigmaSqfree_div_primorial (m := 8) (k := 5)
        (by omega) (by rw [nthPrime_five]; norm_num)
      have h8 : (2 : ℕ) ^ 3 = 8 := by norm_num
      rw [h8] at hs1
      rw [hs1, hs2, P_five]
      constructor <;> norm_num
    · have hs1 := sigmaStar_div_primorial_prime_pow (r := 3) (a := 2) (k := 5)
        (by norm_num) (by omega) (by rw [nthPrime_five]; norm_num)
      have hs2 := sigmaSqfree_div_primorial (m := 9) (k := 5)
        (by omega) (by rw [nthPrime_five]; norm_num)
      have h9 : (3 : ℕ) ^ 2 = 9 := by norm_num
      rw [h9] at hs1
      rw [hs1, hs2, P_five]
      constructor <;> norm_num
    · have hs1 := sigmaStar_div_primorial_prime_pow (r := 11) (a := 1) (k := 5)
        (by norm_num) (by omega) (by rw [nthPrime_five]; norm_num)
      have hs2 := sigmaSqfree_div_primorial (m := 11) (k := 5)
        (by omega) (by rw [nthPrime_five]; norm_num)
      simp only [pow_one] at hs1
      rw [hs1, hs2, P_five]
      constructor <;> norm_num

theorem reduced_ge_two_and_eq {m k : ℕ} (hm0 : 0 < m) (hm_lt : m < nthPrime k) :
    (2 : ℚ) ≤ (sigmaStar (m * primorial k) : ℚ) / (m * primorial k : ℕ) +
        (sigmaSqfree (m * primorial k) : ℚ) / (m * primorial k : ℕ) ∧
      ((sigmaStar (m * primorial k) : ℚ) / (m * primorial k : ℕ) +
        (sigmaSqfree (m * primorial k) : ℚ) / (m * primorial k : ℕ) = 2 ↔
        (k = 0 ∧ m = 1) ∨ (k = 1 ∧ m = 2) ∨ (k = 2 ∧ m = 4)) := by
  have hsf_pos : (0 : ℚ) < (sigmaSqfree (m * primorial k) : ℚ) / (m * primorial k : ℕ) := by
    rw [sigmaSqfree_div_primorial hm0 hm_lt]
    exact div_pos (P_pos k) (Nat.cast_pos.mpr hm0)
  by_cases hq17 : 17 ≤ nthPrime k
  · have hstar := reduced_unitary_abundant hm0 hm_lt hq17
    have hgt : (2 : ℚ) < (sigmaStar (m * primorial k) : ℚ) / (m * primorial k : ℕ) +
        (sigmaSqfree (m * primorial k) : ℚ) / (m * primorial k : ℕ) := by linarith
    refine ⟨hgt.le, ⟨fun heq => by linarith, ?_⟩⟩
    rintro (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩)
    · rw [nthPrime_zero] at hq17; omega
    · rw [nthPrime_one] at hq17; omega
    · rw [nthPrime_two] at hq17; omega
  · have hk6 : k < 6 := by
      by_contra hge
      push Not at hge
      have : 17 ≤ nthPrime k := by rw [← nthPrime_six]; exact nthPrime_strictMono.monotone hge
      omega
    have hq_le : nthPrime k ≤ 13 := by
      rw [← nthPrime_five]
      exact nthPrime_strictMono.monotone (by omega)
    have hm13 : m < 13 := lt_of_lt_of_le hm_lt hq_le
    have hcard_lt3 : m.primeFactors.card < 3 := by
      by_contra hge3
      have h30 : 30 ≤ m := by
        calc 30 = primorial 3 := primorial_three.symm
          _ ≤ primorial m.primeFactors.card := by
              unfold primorial
              exact Finset.prod_le_prod_of_subset_of_one_le
                (Finset.range_mono (by omega)) fun i _ _ => nthPrime_pos i
          _ ≤ m := primorial_card_le_self hm0
      omega
    interval_cases hc : m.primeFactors.card
    · have hm1 : m = 1 := m_eq_one_of_primeFactors_empty hm0 hc
      subst hm1
      rw [sigmaStar_div_primorial_one k, sigmaSqfree_div_primorial_one k]
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · rw [P_zero]
        norm_num
      · have hPk : 3 / 2 ≤ P k := by rw [← P_one]; exact P_mono hk1
        refine ⟨by linarith, ⟨fun heq => by linarith, ?_⟩⟩
        rintro (⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩) <;> omega
    · have hm_mem := j1_classify hm0 hm13 hc
      obtain ⟨hge, heq⟩ := j1_small_cases hm_mem hk6 hm_lt
      refine ⟨hge, ?_⟩
      rw [heq]
      constructor
      · rintro (h | h)
        · right; left; exact h
        · right; right; exact h
      · rintro (⟨rfl, rfl⟩ | h | h)
        · simp at hc
        · left; exact h
        · right; exact h
    · have hm31 : m < 31 := by omega
      have hmem := j2_classify hm0 hm31 hc
      have h6_12 : m ∈ [6, 10, 12] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (try omega) <;> simp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h6_12
      have hgt : (2 : ℚ) < (sigmaStar (m * primorial k) : ℚ) / (m * primorial k : ℕ) +
          (sigmaSqfree (m * primorial k) : ℚ) / (m * primorial k : ℕ) := by
        rcases h6_12 with rfl | rfl | rfl
        · exact j2_lo_m6 hm_lt
        · exact j2_lo_m10 hm_lt
        · exact j2_lo_m12 hm_lt
      refine ⟨hgt.le, ⟨fun heq => by linarith, ?_⟩⟩
      rintro (⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩) <;> simp at h6_12

/-! ## 7. Main Exported Theorems (OEIS `A401714`, `A401715`, `A363082`, `A389216`) -/

/-- **Main Theorem 1 (Karttunen's Conjecture):** For every positive integer `n`,
if `n / rad(n) < q(n)`, then `2 * n ≤ σ*(n) + σ_sf(n)`. -/
theorem karttunen_conjecture (n : ℕ) (hn : 0 < n) (hlt : mPart n < leastNonDivPrime n) :
    2 * n ≤ sigmaStar n + sigmaSqfree n := by
  obtain ⟨R, _, _, _, hm_lt, _, _, hstar_le, hsf_le, _, _⟩ :=
    exists_primorial_reduction hn hlt
  have hm0 : 0 < mPart n := mPart_pos hn
  have hred := (reduced_ge_two_and_eq hm0 hm_lt).1
  have hq : (2 : ℚ) ≤ (sigmaStar n : ℚ) / n + (sigmaSqfree n : ℚ) / n := by linarith
  have hn_pos : (0 : ℚ) < n := Nat.cast_pos.mpr hn
  have hmul : (2 : ℚ) * n ≤ sigmaStar n + sigmaSqfree n := by
    have h2 : (2 : ℚ) * n ≤ ((sigmaStar n : ℚ) / n + (sigmaSqfree n : ℚ) / n) * n :=
      mul_le_mul_of_nonneg_right hq hn_pos.le
    have h3 : ((sigmaStar n : ℚ) / n + (sigmaSqfree n : ℚ) / n) * n =
        (sigmaStar n : ℚ) + (sigmaSqfree n : ℚ) := by
      field_simp
    linarith
  exact_mod_cast hmul

/-- **OEIS Conjecture `A401714(n) ≤ A401715(n)`** (`Nov 2026`). -/
theorem karttunen_oeis_A401714_le_A401715 (n : ℕ) (hn : 0 < n) :
    A401714 n ≤ A401715 n := by
  unfold A401714 A401715
  split_ifs with hlt hle hle
  · exact le_rfl
  · exact absurd (karttunen_conjecture n hn hlt) hle
  · omega
  · exact le_rfl

/-- **OEIS Conjecture `A363082 ⊆ A389216` & `A325977(A363082(n)) ≥ 0`** (`Sept 2025 / Nov 2026`). -/
theorem karttunen_oeis_A363082_sub_A389216 (n : ℕ) (h : inA363082 n) :
    inA389216 n := by
  rcases h with ⟨hn, hnsf, _, hlt⟩
  have hm_lt : mPart n < leastNonDivPrime n := by
    have hmul : mPart n * rad n < leastNonDivPrime n * rad n := by
      simpa [mPart_mul_rad n] using hlt
    exact Nat.lt_of_mul_lt_mul_right hmul
  exact ⟨hn, hnsf, karttunen_conjecture n hn hm_lt⟩

/-- **Main Theorem 2 (Exact Equality Classification):** Under `m(n) < q(n)`,
`σ*(n) + σ_sf(n) = 2 * n` if and only if `n ∈ {1, 4, 24}`. -/
theorem karttunen_equality_cases (n : ℕ) (hn : 0 < n) (hlt : mPart n < leastNonDivPrime n) :
    sigmaStar n + sigmaSqfree n = 2 * n ↔ n = 1 ∨ n = 4 ∨ n = 24 := by
  constructor
  · intro heq
    obtain ⟨R, hR_pos, hn_eq, _, hm_lt, _, _, _, _, hR_strict, hR_one⟩ :=
      exists_primorial_reduction hn hlt
    have hm0 : 0 < mPart n := mPart_pos hn
    obtain ⟨hge, heq_iff⟩ := reduced_ge_two_and_eq hm0 hm_lt
    have hn_pos : (0 : ℚ) < n := Nat.cast_pos.mpr hn
    have hq_eq : (sigmaStar n : ℚ) / n + (sigmaSqfree n : ℚ) / n = 2 := by
      have hcast : (sigmaStar n : ℚ) + (sigmaSqfree n : ℚ) = 2 * (n : ℚ) := by exact_mod_cast heq
      field_simp
      linarith
    have hR1 : R = 1 := by
      by_contra hne
      have hgt1 : 1 < R := by omega
      obtain ⟨hs1, hs2⟩ := hR_strict hgt1
      linarith
    have hn_red : n = mPart n * primorial (Nat.count Nat.Prime (leastNonDivPrime n)) := hR_one hR1
    have hred_eq : (sigmaStar (mPart n * primorial (Nat.count Nat.Prime (leastNonDivPrime n))) : ℚ) /
          (mPart n * primorial (Nat.count Nat.Prime (leastNonDivPrime n)) : ℕ) +
        (sigmaSqfree (mPart n * primorial (Nat.count Nat.Prime (leastNonDivPrime n))) : ℚ) /
          (mPart n * primorial (Nat.count Nat.Prime (leastNonDivPrime n)) : ℕ) = 2 := by
      rw [← hn_red]
      exact hq_eq
    rcases heq_iff.mp hred_eq with ⟨hk0, hm1⟩ | ⟨hk1, hm2⟩ | ⟨hk2, hm4⟩
    · left; rw [hn_red, hk0, hm1, primorial_zero]
    · right; left; rw [hn_red, hk1, hm2, primorial_one]
    · right; right; rw [hn_red, hk2, hm4, primorial_two]
  · rintro (rfl | rfl | rfl)
    · rw [sigmaStar_one, sigmaSqfree_one]
    · have h4 : (4 : ℕ) = 2 * primorial 1 := by rw [primorial_one]
      have hlt' : 2 < nthPrime 1 := by rw [nthPrime_one]; omega
      have hred := (reduced_ge_two_and_eq (m := 2) (k := 1) (by omega) hlt').2.mpr
        (Or.inr (Or.inl ⟨rfl, rfl⟩))
      rw [← h4] at hred
      have hq : (sigmaStar 4 : ℚ) + sigmaSqfree 4 = 2 * 4 := by
        field_simp at hred ⊢
        norm_num at hred
        linarith
      exact_mod_cast hq
    · have h24 : (24 : ℕ) = 4 * primorial 2 := by rw [primorial_two]
      have hlt' : 4 < nthPrime 2 := by rw [nthPrime_two]; omega
      have hred := (reduced_ge_two_and_eq (m := 4) (k := 2) (by omega) hlt').2.mpr
        (Or.inr (Or.inr ⟨rfl, rfl⟩))
      rw [← h24] at hred
      have hq : (sigmaStar 24 : ℚ) + sigmaSqfree 24 = 2 * 24 := by
        field_simp at hred ⊢
        norm_num at hred
        linarith
      exact_mod_cast hq

/-- **Main Theorem 3 (Sharp Unitary Abundance Threshold):** Under `m(n) < q(n)`,
if `q(n) ≥ 17`, then `2 * n < σ*(n)` already holds strictly without adding `σ_sf(n)`. -/
theorem karttunen_unitary_abundant (n : ℕ) (hn : 0 < n) (hlt : mPart n < leastNonDivPrime n)
    (hq17 : 17 ≤ leastNonDivPrime n) :
    2 * n < sigmaStar n := by
  obtain ⟨_, _, _, _, hm_lt, _, _, hstar_le, _, _, _⟩ :=
    exists_primorial_reduction hn hlt
  have hq_k : 17 ≤ nthPrime (Nat.count Nat.Prime (leastNonDivPrime n)) := by
    rwa [nthPrime_count (leastNonDivPrime_prime hn)]
  have hred := reduced_unitary_abundant (mPart_pos hn) hm_lt hq_k
  have hq : (2 : ℚ) < (sigmaStar n : ℚ) / n := lt_of_lt_of_le hred hstar_le
  have hn_pos : (0 : ℚ) < n := Nat.cast_pos.mpr hn
  have hmul : (2 : ℚ) * n < sigmaStar n := by
    rwa [lt_div_iff₀ hn_pos] at hq
  exact_mod_cast hmul

end Karttunen
