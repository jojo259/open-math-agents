import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R2
import Mathlib

/-!
# Proof of Banks–Freiberg–Maynard Lemma 5.2 (Erdős–Rankin Covering Construction)

We prove `OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R2.H2` by an elementary
self-contained Erdős–Rankin covering argument:

1. Elementary Chebyshev dyadic prime-reciprocal upper bound `∑_{p ≤ N} 1/p ≤ 11 log log N + 33`,
   giving both a Mertens lower bound `∏_{p ≤ N} (1 - 1/p) ≥ exp(-66) / (log N)^22` and a finite
   Rankin smooth-number upper bound for `W = ⌊exp((log y)^(1/2))⌋`.
2. Finite Euler product lower bound giving `∏_{p ≤ W} (1 - 1/p) ≤ 1 / log (W + 1)`.
3. Construction of `k` distinct `W`-smooth protected offsets `h i = Q * m_i ≡ 1 (mod 2^s * k!)`
   within `O(y * exp(-(log y)^(1/2)))` of `β i * x * y + y`, ensuring injectivity, admissibility,
   `y`-smoothness of all pairwise differences `h j - h i`, and survival past `a p = 0` for
   medium primes `p ∈ (W, y/4]`.
4. First-moment (averaging) sieve over `p ∈ (L, W] \ {Z}` leaving `o(y / log y)` integers with
   a large prime factor `q > y / 4`.
5. Greedy matching of all remaining uncovered integers in `[1, ⌊z⌋]` to safe reserve primes in
   `(y / 4, y] \ {Z}` whose count is `≥ 0.15 * y / log y` by Chebyshev's bounds.
-/

namespace OMA.Erdos5BFMH2

open Filter Finset Real
open scoped BigOperators Nat.Prime

/- ### Part 1: Elementary real, harmonic, and Chebyshev bounds -/

private lemma inv_le_half_of_two_le {x : ℝ} (hx : 2 ≤ x) : x⁻¹ ≤ 1 / 2 := by
  rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) hx

private lemma exp_neg_two_mul_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp (-2 * t) ≤ 1 - t := by
  have h1 : 1 + 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
  have h2 : 1 ≤ (1 + 2 * t) * (1 - t) := by nlinarith
  have h3 : 1 ≤ Real.exp (2 * t) * (1 - t) :=
    h2.trans (mul_le_mul_of_nonneg_right h1 (by linarith))
  have hexp : 0 < Real.exp (2 * t) := Real.exp_pos _
  rw [show -2 * t = -(2 * t) by ring, Real.exp_neg, inv_eq_one_div, div_le_iff₀ hexp]
  linarith

private lemma inv_one_sub_le_exp_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    (1 - t)⁻¹ ≤ Real.exp (2 * t) := by
  have h := exp_neg_two_mul_le ht0 ht1
  have hpos : 0 < 1 - t := by linarith
  have hexp : 0 < Real.exp (-2 * t) := Real.exp_pos _
  have hinv := inv_anti₀ hexp h
  rwa [show -2 * t = -(2 * t) by ring, Real.exp_neg, inv_inv] at hinv

private lemma harmonic_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hm1R : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      have hdiv : Real.log ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤ (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hmR hm1R)
      rw [Real.log_div hmR.ne' hm1R.ne'] at hdiv
      have hsub : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      linarith
    linarith

private lemma log_succ_le_harmonic (N : ℕ) :
    Real.log ((N + 1 : ℕ) : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hm1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    have hm2 : (0 : ℝ) < (m + 2 : ℕ) := by positivity
    have hstep : Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) ≤
        1 / ((m + 1 : ℕ) : ℝ) := by
      have hdiv : Real.log (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤
          ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hm2 hm1)
      rw [Real.log_div hm2.ne' hm1.ne'] at hdiv
      have hsub : ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = 1 / ((m + 1 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      linarith
    linarith

private lemma sq_succ_le_nine_mul_two_pow {j : ℕ} (hj : 1 ≤ j) :
    (j + 1) ^ 2 ≤ 9 * 2 ^ (j - 1) := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    by_cases hm1 : m = 1
    · subst hm1; norm_num
    · have hm2 : 2 ≤ m := by omega
      have hpow : 2 ^ (m + 1 - 1) = 2 * 2 ^ (m - 1) := by
        have : m + 1 - 1 = (m - 1) + 1 := by omega
        rw [this, pow_succ']
      rw [hpow]
      nlinarith

private lemma dyadic_prime_inv_sum {j : ℕ} (hj : 1 ≤ j) :
    ∑ p ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (p : ℝ)⁻¹ ≤
      11 / ((j + 1 : ℕ) : ℝ) := by
  set S := (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime
  have hsub : S ⊆ (2 ^ (j + 1)).primesLE := by
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_Ico] at hp
    exact Nat.mem_primesLE.mpr ⟨hp.1.2.le, hp.2⟩
  have h2j_pos : (0 : ℝ) < (2 ^ j : ℕ) := by positivity
  have h1 : ∑ p ∈ S, (p : ℝ)⁻¹ ≤ ((2 ^ (j + 1)).primesLE.card : ℝ) / ((2 ^ j : ℕ) : ℝ) :=
    calc ∑ p ∈ S, (p : ℝ)⁻¹
        ≤ ∑ _p ∈ S, ((2 ^ j : ℕ) : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hge : 2 ^ j ≤ p := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
          exact inv_anti₀ h2j_pos (by exact_mod_cast hge)
      _ = (S.card : ℝ) / ((2 ^ j : ℕ) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ ((2 ^ (j + 1)).primesLE.card : ℝ) / ((2 ^ j : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) h2j_pos.le
  have hcard : ((2 ^ (j + 1)).primesLE.card : ℝ) = (Nat.primeCounting (2 ^ (j + 1)) : ℝ) := by
    rw [Nat.primesLE_card_eq_primeCounting]
  have hx1 : (1 : ℝ) < ((2 ^ (j + 1) : ℕ) : ℝ) := by
    have : 1 < 2 ^ (j + 1) := one_lt_pow₀ (by norm_num) (by omega)
    exact_mod_cast this
  have hpi := Chebyshev.pi_le_log4_mul_div hx1
  rw [Nat.floor_natCast] at hpi
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hlogsqrt : Real.log √((2 ^ (j + 1) : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) / 2 * Real.log 2 := by
    rw [Real.log_sqrt (by positivity), Nat.cast_pow, Real.log_pow]
    push_cast; ring
  have hterm1 : Real.log 4 * ((2 ^ (j + 1) : ℕ) : ℝ) / Real.log √((2 ^ (j + 1) : ℕ) : ℝ) /
      ((2 ^ j : ℕ) : ℝ) = 8 / ((j + 1 : ℕ) : ℝ) := by
    rw [hlog4, hlogsqrt]
    have hpow : ((2 ^ (j + 1) : ℕ) : ℝ) = 2 * ((2 ^ j : ℕ) : ℝ) := by
      push_cast; rw [pow_succ']
    rw [hpow]
    have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hlog2.ne', h2j_pos.ne', hj1]
    ring
  have hterm2 : √((2 ^ (j + 1) : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ) ≤ 3 / ((j + 1 : ℕ) : ℝ) := by
    have hj1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_div_iff₀ h2j_pos hj1]
    have hsq : (√((2 ^ (j + 1) : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) ^ 2 ≤
        (3 * ((2 ^ j : ℕ) : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow]
      have hnat := sq_succ_le_nine_mul_two_pow hj
      have hnatR : ((j + 1 : ℕ) : ℝ) ^ 2 ≤ 9 * ((2 ^ (j - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      have h2eq : ((2 ^ (j + 1) : ℕ) : ℝ) * ((2 ^ (j - 1) : ℕ) : ℝ) = ((2 ^ j : ℕ) : ℝ) ^ 2 := by
        rw [← Nat.cast_mul, ← pow_add, ← Nat.cast_pow, ← pow_mul]
        congr 2; omega
      calc ((2 ^ (j + 1) : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) ^ 2
          ≤ ((2 ^ (j + 1) : ℕ) : ℝ) * (9 * ((2 ^ (j - 1) : ℕ) : ℝ)) := by gcongr
        _ = 9 * (((2 ^ (j + 1) : ℕ) : ℝ) * ((2 ^ (j - 1) : ℕ) : ℝ)) := by ring
        _ = 9 * ((2 ^ j : ℕ) : ℝ) ^ 2 := by rw [h2eq]
        _ = 3 ^ 2 * ((2 ^ j : ℕ) : ℝ) ^ 2 := by norm_num
    nlinarith [mul_nonneg (Real.sqrt_nonneg ((2 ^ (j + 1) : ℕ) : ℝ)) hj1.le]
  calc ∑ p ∈ S, (p : ℝ)⁻¹
      ≤ (Nat.primeCounting (2 ^ (j + 1)) : ℝ) / ((2 ^ j : ℕ) : ℝ) := hcard ▸ h1
    _ ≤ (Real.log 4 * ((2 ^ (j + 1) : ℕ) : ℝ) / Real.log √((2 ^ (j + 1) : ℕ) : ℝ) +
          √((2 ^ (j + 1) : ℕ) : ℝ)) / ((2 ^ j : ℕ) : ℝ) := by gcongr
    _ = Real.log 4 * ((2 ^ (j + 1) : ℕ) : ℝ) / Real.log √((2 ^ (j + 1) : ℕ) : ℝ) /
          ((2 ^ j : ℕ) : ℝ) + √((2 ^ (j + 1) : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ) := add_div _ _ _
    _ ≤ 8 / ((j + 1 : ℕ) : ℝ) + 3 / ((j + 1 : ℕ) : ℝ) := by rw [hterm1]; gcongr
    _ = 11 / ((j + 1 : ℕ) : ℝ) := by ring

private lemma sum_inv_primesLE_le {N : ℕ} (hN : 4 ≤ N) :
    ∑ p ∈ N.primesLE, (p : ℝ)⁻¹ ≤ 11 * Real.log (Real.log (N : ℝ)) + 33 := by
  let J := Nat.log 2 N
  have hcover : N.primesLE ⊆ (Finset.Icc 1 J).biUnion
      (fun j => (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime) := by
    intro p hp
    obtain ⟨hpN, hpPrime⟩ := Nat.mem_primesLE.mp hp
    refine Finset.mem_biUnion.mpr ⟨Nat.log 2 p, ?_, ?_⟩
    · refine Finset.mem_Icc.mpr ⟨?_, Nat.log_mono_right hpN⟩
      exact (Nat.le_log_iff_pow_le (by norm_num) hpPrime.pos.ne').mpr (by simpa using hpPrime.two_le)
    · refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, hpPrime⟩
      · exact Nat.pow_log_le_self 2 hpPrime.pos.ne'
      · exact Nat.lt_pow_succ_log_self (by norm_num) p
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 J : Set ℕ)
      (fun j => (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime) := by
    intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hpa hpb
    have ha := Finset.mem_Ico.mp (Finset.mem_filter.mp hpa).1
    have hb := Finset.mem_Ico.mp (Finset.mem_filter.mp hpb).1
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hlt
      omega
    · have : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) hgt
      omega
  have hsum1 : ∑ p ∈ N.primesLE, (p : ℝ)⁻¹ ≤
      ∑ j ∈ Finset.Icc 1 J, 11 / ((j + 1 : ℕ) : ℝ) := by
    calc ∑ p ∈ N.primesLE, (p : ℝ)⁻¹
        ≤ ∑ p ∈ (Finset.Icc 1 J).biUnion
            (fun j => (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime), (p : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => by positivity)
      _ = ∑ j ∈ Finset.Icc 1 J,
            ∑ p ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (p : ℝ)⁻¹ :=
          Finset.sum_biUnion hdisj
      _ ≤ ∑ j ∈ Finset.Icc 1 J, 11 / ((j + 1 : ℕ) : ℝ) :=
          Finset.sum_le_sum fun j hj => dyadic_prime_inv_sum (Finset.mem_Icc.mp hj).1
  have hsum2 : ∑ j ∈ Finset.Icc 1 J, (11 : ℝ) / ((j + 1 : ℕ) : ℝ) ≤
      11 * (1 + Real.log ((J + 1 : ℕ) : ℝ)) := by
    have hshift : ∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ≤
        ∑ m ∈ Finset.Icc 1 (J + 1), (1 : ℝ) / (m : ℝ) := by
      have hinj : ∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) =
          ∑ m ∈ (Finset.Icc 1 J).image (fun j : ℕ => j + 1), (1 : ℝ) / (m : ℝ) := by
        rw [Finset.sum_image (fun a _ b _ h => Nat.add_right_cancel h)]
      rw [hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro m hm
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
      rw [Finset.mem_Icc] at hj ⊢; omega
    calc ∑ j ∈ Finset.Icc 1 J, (11 : ℝ) / ((j + 1 : ℕ) : ℝ)
        = 11 * ∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 11 * ∑ m ∈ Finset.Icc 1 (J + 1), (1 : ℝ) / (m : ℝ) := by gcongr
      _ ≤ 11 * (1 + Real.log ((J + 1 : ℕ) : ℝ)) := by
          gcongr; exact harmonic_le_one_add_log (by omega)
  have hlogN1 : 1 < Real.log (N : ℝ) := by
    have h4 : Real.log (4 : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hN)
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_gt_d9]
  have hJ_le : ((J + 1 : ℕ) : ℝ) ≤ 3 * Real.log (N : ℝ) := by
    have hpow : (2 : ℝ) ^ J ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    have hlogpow : (J : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
      have := Real.log_le_log (by positivity) hpow
      rwa [Real.log_pow] at this
    have h2 : (0.5 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hJ2 : (J : ℝ) ≤ 2 * Real.log (N : ℝ) := by nlinarith
    push_cast; linarith
  have hlog3 : Real.log (3 : ℝ) ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.add_one_le_exp (2 : ℝ)]
  have hlogJ : Real.log ((J + 1 : ℕ) : ℝ) ≤ Real.log (Real.log (N : ℝ)) + 2 := by
    calc Real.log ((J + 1 : ℕ) : ℝ)
        ≤ Real.log (3 * Real.log (N : ℝ)) := Real.log_le_log (by positivity) hJ_le
      _ = Real.log 3 + Real.log (Real.log (N : ℝ)) :=
          Real.log_mul (by norm_num) (by linarith)
      _ ≤ Real.log (Real.log (N : ℝ)) + 2 := by linarith
  linarith

private lemma prod_one_sub_inv_primesLE_ge {N : ℕ} (hN : 4 ≤ N) :
    Real.exp (-66) / (Real.log (N : ℝ)) ^ 22 ≤ ∏ p ∈ N.primesLE, (1 - (p : ℝ)⁻¹) := by
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hprod : Real.exp (-2 * ∑ p ∈ N.primesLE, (p : ℝ)⁻¹) ≤
      ∏ p ∈ N.primesLE, (1 - (p : ℝ)⁻¹) := by
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
    exact exp_neg_two_mul_le (by positivity) (inv_le_half_of_two_le hp2)
  have hsum := sum_inv_primesLE_le hN
  have hexp : Real.exp (-66) / (Real.log (N : ℝ)) ^ 22 =
      Real.exp (-66 - 22 * Real.log (Real.log (N : ℝ))) := by
    rw [Real.exp_sub,
      show (22 : ℝ) * Real.log (Real.log (N : ℝ)) = ((22 : ℕ) : ℝ) * Real.log (Real.log (N : ℝ)) by norm_num,
      Real.exp_nat_mul, Real.exp_log hlogN]
  rw [hexp]
  exact (Real.exp_le_exp.mpr (by linarith)).trans hprod

/- ### Part 2: Finite Euler product, Mertens upper bound, and Rankin smooth bound -/

private lemma sum_smooth_rpow_le_prod {N W : ℕ} (α : ℝ) (hα : 0 < α)
    (T : Finset ℕ) (hT : ∀ n ∈ T, 1 ≤ n ∧ n ≤ N ∧ ∀ p ∈ n.primeFactors, p ≤ W) :
    ∑ n ∈ T, (n : ℝ) ^ (-α) ≤ ∏ p ∈ W.primesLE, (1 - (p : ℝ) ^ (-α))⁻¹ := by
  classical
  let S := W.primesLE
  let B := N + 1
  have hgeom : ∀ p ∈ S, ∑ e ∈ Finset.range B, ((p : ℝ) ^ (-α)) ^ e ≤ (1 - (p : ℝ) ^ (-α))⁻¹ := by
    intro p hp
    have hp2 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.one_lt_of_mem_primesLE hp
    have hr0 : 0 ≤ (p : ℝ) ^ (-α) := by positivity
    have hr1 : (p : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp2 (neg_lt_zero.mpr hα)
    rw [geom_sum_eq hr1.ne]
    rw [div_eq_mul_inv, show ((p : ℝ) ^ (-α)) ^ B - 1 = -(1 - ((p : ℝ) ^ (-α)) ^ B) by ring,
      show (p : ℝ) ^ (-α) - 1 = -(1 - (p : ℝ) ^ (-α)) by ring, neg_mul, inv_neg, mul_neg, neg_neg]
    have hsub : 1 - ((p : ℝ) ^ (-α)) ^ B ≤ 1 := by linarith [pow_nonneg hr0 B]
    have hpos : 0 ≤ (1 - (p : ℝ) ^ (-α))⁻¹ := inv_nonneg.mpr (by linarith)
    nlinarith
  have hprod_ge : ∑ n ∈ T, (n : ℝ) ^ (-α) ≤
      ∏ p : S, ∑ e : Fin B, ((p.1 : ℝ) ^ (-α)) ^ (e : ℕ) := by
    rw [Fintype.prod_sum]
    let Φ : ℕ → (S → Fin B) := fun n p => ⟨min (n.factorization p.1) N, by omega⟩
    have hlt_B : ∀ n ∈ T, ∀ p : S, n.factorization p.1 ≤ N := by
      intro n hn p
      obtain ⟨hn1, hnN, _⟩ := hT n hn
      have hp2 : 2 ≤ p.1 := Nat.two_le_of_mem_primesLE p.2
      have hpow : p.1 ^ (n.factorization p.1) ≤ n :=
        Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p.1)
      have hlt : n.factorization p.1 < 2 ^ (n.factorization p.1) := Nat.lt_two_pow_self
      have h2p : 2 ^ (n.factorization p.1) ≤ p.1 ^ (n.factorization p.1) :=
        Nat.pow_le_pow_left hp2 _
      omega
    have hPhi_val : ∀ n ∈ T, ∀ p : S, ((Φ n p : Fin B) : ℕ) = n.factorization p.1 :=
      fun n hn p => Nat.min_eq_left (hlt_B n hn p)
    have hfac_eq : ∀ n ∈ T, ∏ p : S, p.1 ^ (n.factorization p.1) = n := by
      intro n hn
      obtain ⟨hn1, _, hsm⟩ := hT n hn
      have hsub : n.factorization.support ⊆ S := by
        intro p hp
        rw [Nat.support_factorization] at hp
        exact Nat.mem_primesLE.mpr ⟨hsm p hp, Nat.prime_of_mem_primeFactors hp⟩
      rw [Finset.prod_coe_sort S (fun p => p ^ (n.factorization p))]
      rw [← Finset.prod_subset hsub (fun p _ hp => by
        rw [Finsupp.notMem_support_iff.mp hp, pow_zero])]
      exact Nat.prod_factorization_pow_eq_self (by omega)
    have hinj : Set.InjOn Φ (T : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ heq
      have h1 := hfac_eq n₁ hn₁
      have h2 := hfac_eq n₂ hn₂
      rw [← h1, ← h2]
      refine Finset.prod_congr rfl fun p _ => ?_
      have hpeq : n₁.factorization p.1 = n₂.factorization p.1 := by
        rw [← hPhi_val n₁ hn₁ p, ← hPhi_val n₂ hn₂ p, congrFun heq p]
      rw [hpeq]
    have hval : ∀ n ∈ T, ∏ p : S, ((p.1 : ℝ) ^ (-α)) ^ ((Φ n p : Fin B) : ℕ) = (n : ℝ) ^ (-α) := by
      intro n hn
      have h1 := hfac_eq n hn
      have hprod_rpow : ∏ p : S, ((p.1 : ℝ) ^ (-α)) ^ ((Φ n p : Fin B) : ℕ) =
          (∏ p : S, ((p.1 : ℝ) ^ (n.factorization p.1))) ^ (-α) := by
        rw [← Real.finsetProd_rpow Finset.univ (fun p : S => ((p.1 : ℝ) ^ (n.factorization p.1)))
          (fun p _ => by positivity)]
        refine Finset.prod_congr rfl fun p _ => ?_
        rw [hPhi_val n hn p, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm]
      rw [hprod_rpow]
      have hcast : (∏ p : S, ((p.1 : ℝ) ^ (n.factorization p.1))) = (n : ℝ) := by
        exact_mod_cast h1
      rw [hcast]
    calc ∑ n ∈ T, (n : ℝ) ^ (-α)
        = ∑ n ∈ T, ∏ p : S, ((p.1 : ℝ) ^ (-α)) ^ ((Φ n p : Fin B) : ℕ) :=
          Finset.sum_congr rfl fun n hn => (hval n hn).symm
      _ = ∑ g ∈ T.image Φ, ∏ p : S, ((p.1 : ℝ) ^ (-α)) ^ ((g p : Fin B) : ℕ) :=
          (Finset.sum_image (f := fun g : S → Fin B =>
            ∏ p : S, ((p.1 : ℝ) ^ (-α)) ^ ((g p : Fin B) : ℕ))
            (fun a ha b hb h => hinj ha hb h)).symm
      _ ≤ ∑ g : S → Fin B, ∏ p : S, ((p.1 : ℝ) ^ (-α)) ^ ((g p : Fin B) : ℕ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
  have hfin_eq : (∏ p : S, ∑ e : Fin B, ((p.1 : ℝ) ^ (-α)) ^ (e : ℕ)) =
      ∏ p ∈ S, ∑ e ∈ Finset.range B, ((p : ℝ) ^ (-α)) ^ e := by
    calc (∏ p : S, ∑ e : Fin B, ((p.1 : ℝ) ^ (-α)) ^ (e : ℕ))
        = ∏ p : S, ∑ e ∈ Finset.range B, ((p.1 : ℝ) ^ (-α)) ^ e :=
          Finset.prod_congr rfl fun p _ => Fin.sum_univ_eq_sum_range (fun e => ((p.1 : ℝ) ^ (-α)) ^ e) B
      _ = ∏ p ∈ S, ∑ e ∈ Finset.range B, ((p : ℝ) ^ (-α)) ^ e :=
          Finset.prod_coe_sort S (fun p => ∑ e ∈ Finset.range B, ((p : ℝ) ^ (-α)) ^ e)
  calc ∑ n ∈ T, (n : ℝ) ^ (-α)
      ≤ ∏ p : S, ∑ e : Fin B, ((p.1 : ℝ) ^ (-α)) ^ (e : ℕ) := hprod_ge
    _ = ∏ p ∈ S, ∑ e ∈ Finset.range B, ((p : ℝ) ^ (-α)) ^ e := hfin_eq
    _ ≤ ∏ p ∈ S, (1 - (p : ℝ) ^ (-α))⁻¹ :=
        Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) hgeom

private lemma prod_one_sub_inv_primesLE_le {W : ℕ} (hW : 2 ≤ W) :
    ∏ p ∈ W.primesLE, (1 - (p : ℝ)⁻¹) ≤ 1 / Real.log ((W + 1 : ℕ) : ℝ) := by
  have h1 := sum_smooth_rpow_le_prod (N := W) (W := W) (α := 1) (by norm_num) (Finset.Icc 1 W)
    (fun n hn => by
      obtain ⟨hn1, hnW⟩ := Finset.mem_Icc.mp hn
      exact ⟨hn1, hnW, fun p hp => (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans hnW⟩)
  have heq1 : ∑ n ∈ Finset.Icc 1 W, (n : ℝ) ^ (-(1 : ℝ)) =
      ∑ n ∈ Finset.Icc 1 W, (1 : ℝ) / (n : ℝ) := by
    refine Finset.sum_congr rfl fun n _ => by rw [Real.rpow_neg_one, one_div]
  have heq2 : ∏ p ∈ W.primesLE, (1 - (p : ℝ) ^ (-(1 : ℝ)))⁻¹ =
      (∏ p ∈ W.primesLE, (1 - (p : ℝ)⁻¹))⁻¹ := by
    rw [Finset.prod_inv_distrib]
    refine congrArg Inv.inv (Finset.prod_congr rfl fun p _ => by rw [Real.rpow_neg_one])
  rw [heq1, heq2] at h1
  have hlog : Real.log ((W + 1 : ℕ) : ℝ) ≤ (∏ p ∈ W.primesLE, (1 - (p : ℝ)⁻¹))⁻¹ :=
    (log_succ_le_harmonic W).trans h1
  have hlog_pos : 0 < Real.log ((W + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < W + 1 by omega))
  have hprod_pos : 0 < ∏ p ∈ W.primesLE, (1 - (p : ℝ)⁻¹) := by
    refine Finset.prod_pos fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
    linarith [inv_le_half_of_two_le hp2]
  have hmul : Real.log ((W + 1 : ℕ) : ℝ) * ∏ p ∈ W.primesLE, (1 - (p : ℝ)⁻¹) ≤ 1 := by
    calc Real.log ((W + 1 : ℕ) : ℝ) * ∏ p ∈ W.primesLE, (1 - (p : ℝ)⁻¹)
        ≤ (∏ p ∈ W.primesLE, (1 - (p : ℝ)⁻¹))⁻¹ * ∏ p ∈ W.primesLE, (1 - (p : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right hlog hprod_pos.le
      _ = 1 := inv_mul_cancel₀ hprod_pos.ne'
  rw [le_div_iff₀ hlog_pos, mul_comm]
  exact hmul

private def smoothFinset (N W : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => ∀ p ∈ n.primeFactors, p ≤ W)

private lemma smoothFinset_card_le {N W : ℕ} (hN : 1 ≤ N) (hW : 8 ≤ W) :
    ((smoothFinset N W).card : ℝ) ≤
      1024 * Real.exp 198 * (N : ℝ) * (Real.log (W : ℝ)) ^ 66 *
        Real.exp (-Real.log (N : ℝ) / Real.log (W : ℝ)) := by
  have hlogW2 : 2 < Real.log (W : ℝ) := by
    have h8 : Real.log (8 : ℝ) ≤ Real.log (W : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hW)
    have hlog8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_gt_d9]
  let σ : ℝ := 1 - 1 / Real.log (W : ℝ)
  have hσ_lo : (1 : ℝ) / 2 ≤ σ := by
    dsimp [σ]
    have : 1 / Real.log (W : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hlogW2.le
    linarith
  have hσ_pos : 0 < σ := by linarith
  have hcard_le : ((smoothFinset N W).card : ℝ) ≤
      (N : ℝ) ^ σ * ∑ n ∈ smoothFinset N W, (n : ℝ) ^ (-σ) := by
    rw [Finset.mul_sum, Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [Nat.cast_one, Real.rpow_neg hn_pos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hn_pos σ)]
    exact Real.rpow_le_rpow hn_pos.le (by exact_mod_cast hnN) hσ_pos.le
  have heuler := sum_smooth_rpow_le_prod (N := N) (W := W) σ hσ_pos (smoothFinset N W)
    (fun n hn => by
      obtain ⟨hIcc, hsm⟩ := Finset.mem_filter.mp hn
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hIcc
      exact ⟨h1, h2, hsm⟩)
  have hprod_bound : ∏ p ∈ W.primesLE, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤
      1024 * Real.exp 198 * (Real.log (W : ℝ)) ^ 66 := by
    let P_lo := W.primesLE.filter (fun p => p ≤ 5)
    let P_hi := W.primesLE.filter (fun p => ¬ p ≤ 5)
    have hsplit : ∏ p ∈ W.primesLE, (1 - (p : ℝ) ^ (-σ))⁻¹ =
        (∏ p ∈ P_lo, (1 - (p : ℝ) ^ (-σ))⁻¹) * (∏ p ∈ P_hi, (1 - (p : ℝ) ^ (-σ))⁻¹) :=
      (Finset.prod_filter_mul_prod_filter_not W.primesLE (fun p => p ≤ 5) _).symm
    rw [hsplit]
    have hlo : ∏ p ∈ P_lo, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤ 1024 := by
      have hsub5 : P_lo ⊆ Finset.Icc 1 5 := by
        intro p hp
        obtain ⟨hpW, hp5⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hpW).one_le, hp5⟩
      calc ∏ p ∈ P_lo, (1 - (p : ℝ) ^ (-σ))⁻¹
          ≤ ∏ _p ∈ P_lo, (4 : ℝ) := by
            refine Finset.prod_le_prod (fun p hp => ?_) fun p hp => ?_
            · have hp2 : (1 : ℝ) < (p : ℝ) := by
                exact_mod_cast Nat.one_lt_of_mem_primesLE (Finset.mem_filter.mp hp).1
              have hlt : (p : ℝ) ^ (-σ) < 1 :=
                Real.rpow_lt_one_of_one_lt_of_neg hp2 (neg_lt_zero.mpr hσ_pos)
              exact inv_nonneg.mpr (by linarith)
            · have hp2 : (2 : ℝ) ≤ p := by
                exact_mod_cast Nat.two_le_of_mem_primesLE (Finset.mem_filter.mp hp).1
              have h1 : (p : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
                calc (p : ℝ) ^ (-σ)
                    ≤ (2 : ℝ) ^ (-σ) :=
                      Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (neg_nonpos.mpr hσ_pos.le)
                  _ ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
                      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              have h2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
                rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
                have hsqrt : (4 : ℝ) / 3 ≤ √2 := by
                  rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
                rw [inv_le_comm₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
                linarith
              have hpos : (1 : ℝ) / 4 ≤ 1 - (p : ℝ) ^ (-σ) := by linarith
              calc (1 - (p : ℝ) ^ (-σ))⁻¹ ≤ ((1 : ℝ) / 4)⁻¹ := inv_anti₀ (by norm_num) hpos
                _ = 4 := by norm_num
        _ = (4 : ℝ) ^ P_lo.card := Finset.prod_const _
        _ ≤ (4 : ℝ) ^ 5 := pow_le_pow_right₀ (by norm_num) ((Finset.card_le_card hsub5).trans (by decide))
        _ = 1024 := by norm_num
    have hhi : ∏ p ∈ P_hi, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤ Real.exp 198 * (Real.log (W : ℝ)) ^ 66 := by
      have hterm : ∀ p ∈ P_hi, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤ Real.exp (6 * (p : ℝ)⁻¹) := by
        intro p hp
        obtain ⟨hpW, hp6⟩ := Finset.mem_filter.mp hp
        have hp6' : (6 : ℝ) ≤ p := by exact_mod_cast (show 6 ≤ p by omega)
        have hpW' : (p : ℝ) ≤ W := by exact_mod_cast (Nat.mem_primesLE.mp hpW).1
        have hp_pos : (0 : ℝ) < p := by linarith
        have hpow_le : (p : ℝ) ^ (1 / Real.log (W : ℝ)) ≤ 3 := by
          rw [Real.rpow_def_of_pos hp_pos]
          have hlogp : Real.log (p : ℝ) ≤ Real.log (W : ℝ) := Real.log_le_log hp_pos hpW'
          have hdiv : Real.log (p : ℝ) * (1 / Real.log (W : ℝ)) ≤ 1 := by
            rw [mul_one_div, div_le_one (by linarith)]; exact hlogp
          exact (Real.exp_le_exp.mpr hdiv).trans Real.exp_one_lt_three.le
        have hpsig : (p : ℝ) ^ (-σ) ≤ 3 * (p : ℝ)⁻¹ := by
          have heq : -σ = -1 + 1 / Real.log (W : ℝ) := by dsimp [σ]; ring
          rw [heq, Real.rpow_add hp_pos, Real.rpow_neg_one, mul_comm]
          exact mul_le_mul_of_nonneg_right hpow_le (by positivity)
        have hpsig_half : (p : ℝ) ^ (-σ) ≤ 1 / 2 := by
          have : 3 * (p : ℝ)⁻¹ ≤ 1 / 2 := by
            rw [mul_inv_le_iff₀ hp_pos]; linarith
          exact hpsig.trans this
        calc (1 - (p : ℝ) ^ (-σ))⁻¹
            ≤ Real.exp (2 * (p : ℝ) ^ (-σ)) := inv_one_sub_le_exp_two_mul (by positivity) hpsig_half
          _ ≤ Real.exp (6 * (p : ℝ)⁻¹) := Real.exp_le_exp.mpr (by linarith)
      have hprod1 : ∏ p ∈ P_hi, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤
          Real.exp (6 * ∑ p ∈ W.primesLE, (p : ℝ)⁻¹) := by
        calc ∏ p ∈ P_hi, (1 - (p : ℝ) ^ (-σ))⁻¹
            ≤ ∏ p ∈ P_hi, Real.exp (6 * (p : ℝ)⁻¹) := by
              refine Finset.prod_le_prod (fun p hp => ?_) hterm
              have hp2 : (1 : ℝ) < (p : ℝ) := by
                exact_mod_cast Nat.one_lt_of_mem_primesLE (Finset.mem_filter.mp hp).1
              have hlt : (p : ℝ) ^ (-σ) < 1 :=
                Real.rpow_lt_one_of_one_lt_of_neg hp2 (neg_lt_zero.mpr hσ_pos)
              exact inv_nonneg.mpr (by linarith)
          _ = Real.exp (∑ p ∈ P_hi, 6 * (p : ℝ)⁻¹) := (Real.exp_sum _ _).symm
          _ = Real.exp (6 * ∑ p ∈ P_hi, (p : ℝ)⁻¹) := by rw [Finset.mul_sum]
          _ ≤ Real.exp (6 * ∑ p ∈ W.primesLE, (p : ℝ)⁻¹) := by
              refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by norm_num))
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ => by positivity)
      have hsum := sum_inv_primesLE_le (show 4 ≤ W by omega)
      have hexp : Real.exp 198 * (Real.log (W : ℝ)) ^ 66 =
          Real.exp (6 * (11 * Real.log (Real.log (W : ℝ)) + 33)) := by
        rw [show 6 * (11 * Real.log (Real.log (W : ℝ)) + 33) =
            198 + ((66 : ℕ) : ℝ) * Real.log (Real.log (W : ℝ)) by norm_num; ring,
          Real.exp_add, Real.exp_nat_mul, Real.exp_log (by linarith)]
      rw [hexp]
      exact hprod1.trans (Real.exp_le_exp.mpr (by linarith))
    have hlo_nn : 0 ≤ ∏ p ∈ P_lo, (1 - (p : ℝ) ^ (-σ))⁻¹ :=
      Finset.prod_nonneg fun p hp => inv_nonneg.mpr (by
        have hp2 : (1 : ℝ) < (p : ℝ) := by
          exact_mod_cast Nat.one_lt_of_mem_primesLE (Finset.mem_filter.mp hp).1
        linarith [Real.rpow_lt_one_of_one_lt_of_neg hp2 (neg_lt_zero.mpr hσ_pos)])
    have hhi_nn : 0 ≤ ∏ p ∈ P_hi, (1 - (p : ℝ) ^ (-σ))⁻¹ :=
      Finset.prod_nonneg fun p hp => inv_nonneg.mpr (by
        have hp2 : (1 : ℝ) < (p : ℝ) := by
          exact_mod_cast Nat.one_lt_of_mem_primesLE (Finset.mem_filter.mp hp).1
        linarith [Real.rpow_lt_one_of_one_lt_of_neg hp2 (neg_lt_zero.mpr hσ_pos)])
    calc (∏ p ∈ P_lo, (1 - (p : ℝ) ^ (-σ))⁻¹) * (∏ p ∈ P_hi, (1 - (p : ℝ) ^ (-σ))⁻¹)
        ≤ 1024 * (Real.exp 198 * (Real.log (W : ℝ)) ^ 66) :=
          mul_le_mul hlo hhi hhi_nn (by norm_num)
      _ = 1024 * Real.exp 198 * (Real.log (W : ℝ)) ^ 66 := by ring
  have hNpow : (N : ℝ) ^ σ = (N : ℝ) * Real.exp (-Real.log (N : ℝ) / Real.log (W : ℝ)) := by
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    rw [show σ = 1 + -(1 / Real.log (W : ℝ)) by dsimp [σ]; ring,
      Real.rpow_add hN_pos, Real.rpow_one, Real.rpow_def_of_pos hN_pos]
    congr 2; ring
  calc ((smoothFinset N W).card : ℝ)
      ≤ (N : ℝ) ^ σ * ∑ n ∈ smoothFinset N W, (n : ℝ) ^ (-σ) := hcard_le
    _ ≤ (N : ℝ) ^ σ * (∏ p ∈ W.primesLE, (1 - (p : ℝ) ^ (-σ))⁻¹) := by
        gcongr
    _ ≤ (N : ℝ) ^ σ * (1024 * Real.exp 198 * (Real.log (W : ℝ)) ^ 66) := by
        gcongr
    _ = 1024 * Real.exp 198 * (N : ℝ) * (Real.log (W : ℝ)) ^ 66 *
          Real.exp (-Real.log (N : ℝ) / Real.log (W : ℝ)) := by rw [hNpow]; ring

/- ### Part 3: Combinatorial helpers (greedy matching and first-moment sieve) -/

private lemma greedy_injective_match {α β : Type*} [DecidableEq α] [DecidableEq β] [Nonempty β]
    (U : Finset α) (P : Finset β) (forb : α → Finset β)
    (hcap : ∀ u ∈ U, U.card + (forb u).card ≤ P.card) :
    ∃ f : α → β, Set.InjOn f (U : Set α) ∧ ∀ u ∈ U, f u ∈ P ∧ f u ∉ forb u := by
  classical
  induction U using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.arbitrary _, by simp, by simp⟩
  | @insert a U' ha ih =>
    have hcap' : ∀ u ∈ U', U'.card + (forb u).card ≤ P.card := fun u hu => by
      have h := hcap u (Finset.mem_insert_of_mem hu)
      rw [Finset.card_insert_of_notMem ha] at h; omega
    obtain ⟨f', hinj', hmem'⟩ := ih hcap'
    let used : Finset β := U'.image f' ∪ forb a
    have hused_card : used.card < P.card := by
      have h1 : used.card ≤ (U'.image f').card + (forb a).card := Finset.card_union_le _ _
      have h2 : (U'.image f').card ≤ U'.card := Finset.card_image_le
      have h3 := hcap a (Finset.mem_insert_self a U')
      rw [Finset.card_insert_of_notMem ha] at h3
      omega
    have hdiff : (P \ used).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hem
      have hsub : P ⊆ used := Finset.sdiff_eq_empty_iff_subset.mp hem
      have := Finset.card_le_card hsub
      omega
    obtain ⟨b, hb⟩ := hdiff
    obtain ⟨hbP, hbnot⟩ := Finset.mem_sdiff.mp hb
    have hb_not_img : b ∉ U'.image f' := fun h => hbnot (Finset.mem_union_left _ h)
    have hb_not_forb : b ∉ forb a := fun h => hbnot (Finset.mem_union_right _ h)
    let f : α → β := fun x => if x = a then b else f' x
    refine ⟨f, ?_, ?_⟩
    · intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_insert] at hx hy
      rcases hx with rfl | hx' <;> rcases hy with rfl | hy'
      · rfl
      · have hne : y ≠ x := by rintro rfl; exact ha hy'
        simp only [f, ↓reduceIte, if_neg hne] at hxy
        exact (hb_not_img (Finset.mem_image.mpr ⟨y, hy', hxy.symm⟩)).elim
      · have hne : x ≠ y := by rintro rfl; exact ha hx'
        simp only [f, ↓reduceIte, if_neg hne] at hxy
        exact (hb_not_img (Finset.mem_image.mpr ⟨x, hx', hxy⟩)).elim
      · have hnx : x ≠ a := by rintro rfl; exact ha hx'
        have hny : y ≠ a := by rintro rfl; exact ha hy'
        simp only [f, if_neg hnx, if_neg hny] at hxy
        exact hinj' hx' hy' hxy
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · simp [f, hbP, hb_not_forb]
      · have hnu : u ≠ a := by rintro rfl; exact ha hu'
        simp only [f, if_neg hnu]
        exact hmem' u hu'

private lemma dvd_add_mod_complement {p g : ℕ} (hp : 0 < p) :
    p ∣ g + (p - g % p) % p := by
  have hlt : g % p < p := Nat.mod_lt g hp
  by_cases h0 : g % p = 0
  · rw [h0, Nat.sub_zero, Nat.mod_self, add_zero]
    exact Nat.dvd_of_mod_eq_zero h0
  · have hlt' : p - g % p < p := by omega
    rw [Nat.mod_eq_of_lt hlt']
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_eq_of_lt hlt',
      Nat.add_sub_cancel' hlt.le, Nat.mod_self]

private lemma dvd_add_iff_mod_eq {p x g : ℕ} (hp : 0 < p) :
    p ∣ x + (p - g % p) % p ↔ x % p = g % p := by
  have hlt : g % p < p := Nat.mod_lt g hp
  have hlt' : x % p < p := Nat.mod_lt x hp
  by_cases h0 : g % p = 0
  · rw [h0, Nat.sub_zero, Nat.mod_self, add_zero, Nat.dvd_iff_mod_eq_zero]
  · have hsub : p - g % p < p := by omega
    rw [Nat.mod_eq_of_lt hsub, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_eq_of_lt hsub]
    constructor
    · intro h
      have h1 : x % p + (p - g % p) = p := by
        have hlt2 : x % p + (p - g % p) < 2 * p := by omega
        have hpos2 : 0 < x % p + (p - g % p) := by omega
        obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h
        have hq1 : q = 1 := by nlinarith
        rw [hq1, mul_one] at hq
        exact hq
      omega
    · intro h; rw [h, Nat.add_sub_cancel' hlt.le, Nat.mod_self]

private lemma exists_avoiding_residue {k p : ℕ} (hk : k < p) (h : Fin k → ℕ) :
    ∃ r ∈ Finset.range p, ∀ i : Fin k, ¬ p ∣ h i + r := by
  classical
  have hp : 0 < p := by omega
  let bad : Finset ℕ := Finset.univ.image (fun i : Fin k => (p - h i % p) % p)
  have hbad_card : bad.card < (Finset.range p).card := by
    calc bad.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := by simp
      _ < p := hk
      _ = (Finset.range p).card := (Finset.card_range p).symm
  obtain ⟨r, hr, hrnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_card
  refine ⟨r, hr, fun i hdvd => hrnot ?_⟩
  refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
  have hrlt : r < p := Finset.mem_range.mp hr
  have hmod : (h i + r) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
  rw [Nat.add_mod, Nat.mod_eq_of_lt hrlt] at hmod
  have hhi_lt : h i % p < p := Nat.mod_lt (h i) hp
  by_cases h0 : h i % p = 0
  · rw [h0, zero_add, Nat.mod_eq_of_lt hrlt] at hmod
    rw [h0, Nat.sub_zero, Nat.mod_self, hmod]
  · have hsum : h i % p + r = p := by
      have hlt2 : h i % p + r < 2 * p := by omega
      have hpos2 : 0 < h i % p + r := by omega
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
      have hq1 : q = 1 := by nlinarith
      rw [hq1, mul_one] at hq
      exact hq
    have hsub : p - h i % p = r := by omega
    rw [hsub, Nat.mod_eq_of_lt hrlt]

private lemma sieve_first_moment {k : ℕ} (h : Fin k → ℕ) (P0 S0 : Finset ℕ)
    (hP0 : ∀ p ∈ P0, p.Prime ∧ 2 * k + 2 < p)
    (_hS0 : ∀ g ∈ S0, ∀ i : Fin k, h i ≠ g)
    {M_bad : ℝ}
    (hbad_bound : ∀ g ∈ S0,
      (∏ p ∈ P0.filter (fun p => ∃ i : Fin k, p ∣ Int.natAbs ((g : ℤ) - (h i : ℤ))),
        (1 - (p : ℝ)⁻¹)⁻¹) ≤ M_bad) :
    ∃ ω : P0 → ℕ,
      (∀ p : P0, ω p < p.1 ∧ ∀ i : Fin k, ¬ p.1 ∣ h i + ω p) ∧
      (((S0.filter (fun g => ∀ p : P0, ¬ p.1 ∣ g + ω p)).card : ℝ) ≤
        (S0.card : ℝ) * M_bad * ∏ p ∈ P0, (1 - (p : ℝ)⁻¹)) := by
  classical
  let A : P0 → Finset ℕ := fun p => (Finset.range p.1).filter (fun r => ∀ i : Fin k, ¬ p.1 ∣ h i + r)
  have hA_ne : ∀ p : P0, (A p).Nonempty := fun p => by
    obtain ⟨r, hr, hno⟩ := exists_avoiding_residue (p := p.1) (by have := (hP0 p.1 p.2).2; omega) h
    exact ⟨r, Finset.mem_filter.mpr ⟨hr, hno⟩⟩
  let Ω : Finset (P0 → ℕ) := Fintype.piFinset A
  have hΩ_ne : Ω.Nonempty := Fintype.piFinset_nonempty.mpr hA_ne
  have hΩ_card_pos : (0 : ℝ) < (Ω.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hΩ_ne
  have hsum_eq :
      (∑ ω ∈ Ω, ((S0.filter (fun g => ∀ p : P0, ¬ p.1 ∣ g + ω p)).card : ℝ)) =
      ∑ g ∈ S0, ∏ p : P0, (((A p).filter (fun r => ¬ p.1 ∣ g + r)).card : ℝ) := by
    norm_cast
    conv_lhs =>
      arg 2
      ext ω
      rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Finset.card_filter]
    have hfilt : Ω.filter (fun ω => ∀ p : P0, ¬ p.1 ∣ g + ω p) =
        Fintype.piFinset (fun p : P0 => (A p).filter (fun r => ¬ p.1 ∣ g + r)) := by
      ext ω
      simp only [Ω, Finset.mem_filter, Fintype.mem_piFinset]
      exact ⟨fun ⟨h1, h2⟩ p => ⟨h1 p, h2 p⟩, fun h => ⟨fun p => (h p).1, fun p => (h p).2⟩⟩
    rw [hfilt, Fintype.card_piFinset]
  have hΩ_card : (Ω.card : ℝ) = ∏ p : P0, ((A p).card : ℝ) := by
    simp [Ω, Fintype.card_piFinset]
  have hterm_le : ∀ g ∈ S0,
      (∏ p : P0, (((A p).filter (fun r => ¬ p.1 ∣ g + r)).card : ℝ)) ≤
      (Ω.card : ℝ) * (M_bad * ∏ p ∈ P0, (1 - (p : ℝ)⁻¹)) := by
    intro g hg
    rw [hΩ_card, ← Finset.prod_coe_sort P0 (fun p => (1 - (p : ℝ)⁻¹))]
    have hA_pos : ∀ p : P0, (0 : ℝ) < ((A p).card : ℝ) := fun p =>
      by exact_mod_cast Finset.card_pos.mpr (hA_ne p)
    have hdiv : (∏ p : P0, (((A p).filter (fun r => ¬ p.1 ∣ g + r)).card : ℝ)) /
        (∏ p : P0, ((A p).card : ℝ)) =
        ∏ p : P0, ((((A p).filter (fun r => ¬ p.1 ∣ g + r)).card : ℝ) / ((A p).card : ℝ)) := by
      rw [Finset.prod_div_distrib]
    rw [← div_le_iff₀' (Finset.prod_pos fun p _ => hA_pos p), hdiv]
    let badPred : ℕ → Prop := fun p => ∃ i : Fin k, p ∣ Int.natAbs ((g : ℤ) - (h i : ℤ))
    have hfactor : ∀ p : P0,
        (((A p).filter (fun r => ¬ p.1 ∣ g + r)).card : ℝ) / ((A p).card : ℝ) ≤
        (1 - (p.1 : ℝ)⁻¹) * (if badPred p.1 then (1 - (p.1 : ℝ)⁻¹)⁻¹ else 1) := by
      intro p
      have hp_prime := (hP0 p.1 p.2).1
      have hp_pos := hp_prime.pos
      have hp_two : (2 : ℝ) ≤ p.1 := by exact_mod_cast hp_prime.two_le
      have h1sub_pos : 0 < 1 - (p.1 : ℝ)⁻¹ := by linarith [inv_le_half_of_two_le hp_two]
      by_cases hb : badPred p.1
      · rw [if_pos hb, mul_inv_cancel₀ h1sub_pos.ne']
        rw [div_le_one (hA_pos p)]
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      · rw [if_neg hb, mul_one]
        let rg := (p.1 - g % p.1) % p.1
        have hrg_lt : rg < p.1 := Nat.mod_lt _ hp_pos
        have hrg_mem : rg ∈ A p := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrg_lt, fun i hdvd => hb ⟨i, ?_⟩⟩
          have hmod : h i % p.1 = g % p.1 := (dvd_add_iff_mod_eq hp_pos).mp hdvd
          have hzdvd : (p.1 : ℤ) ∣ (g : ℤ) - (h i : ℤ) := by
            rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod]
            have h1 : (g : ℤ) % (p.1 : ℤ) = (h i : ℤ) % (p.1 : ℤ) := by exact_mod_cast hmod.symm
            rw [h1, sub_self, Int.zero_emod]
          exact Int.natCast_dvd.mp hzdvd
        have hrg_not : rg ∉ (A p).filter (fun r => ¬ p.1 ∣ g + r) := by
          intro hm
          exact (Finset.mem_filter.mp hm).2 (dvd_add_mod_complement hp_pos)
        have hsub_erase : (A p).filter (fun r => ¬ p.1 ∣ g + r) ⊆ (A p).erase rg := by
          intro r hr
          refine Finset.mem_erase.mpr ⟨fun hreq => hrg_not (hreq ▸ hr), (Finset.mem_filter.mp hr).1⟩
        have hcard_le : ((A p).filter (fun r => ¬ p.1 ∣ g + r)).card ≤ (A p).card - 1 := by
          have := Finset.card_le_card hsub_erase
          rwa [Finset.card_erase_of_mem hrg_mem] at this
        have hA_le_p : ((A p).card : ℝ) ≤ (p.1 : ℝ) := by
          have hsub : A p ⊆ Finset.range p.1 := Finset.filter_subset _ _
          have := Finset.card_le_card hsub
          rw [Finset.card_range] at this; exact_mod_cast this
        have hA_ge1 : 1 ≤ (A p).card := Finset.card_pos.mpr (hA_ne p)
        calc (((A p).filter (fun r => ¬ p.1 ∣ g + r)).card : ℝ) / ((A p).card : ℝ)
            ≤ (((A p).card - 1 : ℕ) : ℝ) / ((A p).card : ℝ) := by
              gcongr
          _ = 1 - ((A p).card : ℝ)⁻¹ := by
              rw [Nat.cast_sub hA_ge1, Nat.cast_one, sub_div, div_self (hA_pos p).ne', one_div]
          _ ≤ 1 - (p.1 : ℝ)⁻¹ := by
              gcongr
    calc ∏ p : P0, ((((A p).filter (fun r => ¬ p.1 ∣ g + r)).card : ℝ) / ((A p).card : ℝ))
        ≤ ∏ p : P0, ((1 - (p.1 : ℝ)⁻¹) * (if badPred p.1 then (1 - (p.1 : ℝ)⁻¹)⁻¹ else 1)) :=
          Finset.prod_le_prod (fun _ _ => by positivity) (fun p _ => hfactor p)
      _ = (∏ p : P0, (1 - (p.1 : ℝ)⁻¹)) *
            (∏ p : P0, (if badPred p.1 then (1 - (p.1 : ℝ)⁻¹)⁻¹ else 1)) := Finset.prod_mul_distrib
      _ = (∏ p : P0, (1 - (p.1 : ℝ)⁻¹)) *
            (∏ p ∈ P0.filter badPred, (1 - (p : ℝ)⁻¹)⁻¹) := by
          congr 1
          rw [Finset.prod_coe_sort P0 (fun p => if badPred p then (1 - (p : ℝ)⁻¹)⁻¹ else 1),
            ← Finset.prod_filter (p := badPred)]
      _ ≤ (∏ p : P0, (1 - (p.1 : ℝ)⁻¹)) * M_bad := by
          gcongr
          · exact Finset.prod_nonneg fun p _ => by
              have hp2 : (2 : ℝ) ≤ p.1 := by exact_mod_cast (hP0 p.1 p.2).1.two_le
              linarith [inv_le_half_of_two_le hp2]
          · exact hbad_bound g hg
      _ = M_bad * ∏ p : P0, (1 - (p.1 : ℝ)⁻¹) := mul_comm _ _
  have htot : (∑ ω ∈ Ω, ((S0.filter (fun g => ∀ p : P0, ¬ p.1 ∣ g + ω p)).card : ℝ)) ≤
      (Ω.card : ℝ) * ((S0.card : ℝ) * M_bad * ∏ p ∈ P0, (1 - (p : ℝ)⁻¹)) := by
    rw [hsum_eq]
    calc ∑ g ∈ S0, ∏ p : P0, (((A p).filter (fun r => ¬ p.1 ∣ g + r)).card : ℝ)
        ≤ ∑ _g ∈ S0, ((Ω.card : ℝ) * (M_bad * ∏ p ∈ P0, (1 - (p : ℝ)⁻¹))) :=
          Finset.sum_le_sum hterm_le
      _ = (S0.card : ℝ) * ((Ω.card : ℝ) * (M_bad * ∏ p ∈ P0, (1 - (p : ℝ)⁻¹))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (Ω.card : ℝ) * ((S0.card : ℝ) * M_bad * ∏ p ∈ P0, (1 - (p : ℝ)⁻¹)) := by ring
  have htot' : (∑ ω ∈ Ω, ((S0.filter (fun g => ∀ p : P0, ¬ p.1 ∣ g + ω p)).card : ℝ)) ≤
      ∑ _ω ∈ Ω, ((S0.card : ℝ) * M_bad * ∏ p ∈ P0, (1 - (p : ℝ)⁻¹)) := by
    simpa [Finset.sum_const, nsmul_eq_mul] using htot
  obtain ⟨ω, hωΩ, hωle⟩ := Finset.exists_le_of_sum_le hΩ_ne htot'
  refine ⟨ω, fun p => ?_, hωle⟩
  have hmem := (Fintype.mem_piFinset.mp hωΩ) p
  obtain ⟨hr, hno⟩ := Finset.mem_filter.mp hmem
  exact ⟨Finset.mem_range.mp hr, hno⟩

/- ### Part 4: Reserve prime count and Kind C upper bound via Chebyshev -/

private lemma reserve_primes_eventually :
    ∀ᶠ y : ℝ in atTop, ∀ Z : ℕ,
      (0.15 : ℝ) * y / Real.log y ≤
        (((Nat.floor y).primesLE.filter (fun p : ℕ => y / 4 < (p : ℝ) ∧ p ≠ Z)).card : ℝ) := by
  have hup := (Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 4) tendsto_id).eventually
    (Chebyshev.eventually_primeCounting_le (ε := 0.1) (by norm_num))
  have hlog_div : ∀ᶠ y : ℝ in atTop, Real.log (y / 4) ≥ (5 / 6 : ℝ) * Real.log y := by
    filter_upwards [eventually_ge_atTop (Real.exp 12)] with y hy
    have hy0 : 0 < y := (Real.exp_pos 12).trans_le hy
    have hlog12 : 12 ≤ Real.log y := by
      have := Real.log_le_log (Real.exp_pos 12) hy; rwa [Real.log_exp] at this
    rw [Real.log_div hy0.ne' (by norm_num)]
    have hlog4 : Real.log 4 < 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
      linarith [Real.log_two_lt_d9]
    linarith
  have hlog_small : ∀ᶠ y : ℝ in atTop, Real.log (y + 2) + 2 * Real.log y ≤ 0.04 * y := by
    filter_upwards [eventually_ge_atTop (100000 : ℝ)] with y hy
    have h1 : Real.log (y + 2) ≤ (y + 2) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) :=
      Real.log_le_rpow_div (by linarith) (by norm_num)
    have h2 : Real.log y ≤ y ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) :=
      Real.log_le_rpow_div (by linarith) (by norm_num)
    have hsq1 : (y + 2) ^ (1 / 2 : ℝ) ≤ 0.005 * y := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by linarith)]; nlinarith
    have hsq2 : y ^ (1 / 2 : ℝ) ≤ 0.005 * y := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by linarith)]; nlinarith
    linarith
  filter_upwards [hup, hlog_div, hlog_small, eventually_ge_atTop (1000 : ℝ)] with y hy_up hy_ld hy_ls hy1000 Z
  dsimp only [id_eq] at hy_up
  have hy_pos : 0 < y := by linarith
  have hlog_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hlow := Chebyshev.pi_ge' (show 1 < y by linarith)
  have hcard_ge : (Nat.primeCounting (Nat.floor y) : ℝ) -
      (Nat.primeCounting (Nat.floor (y / 4)) : ℝ) - 1 ≤
      (((Nat.floor y).primesLE.filter (fun p : ℕ => y / 4 < (p : ℝ) ∧ p ≠ Z)).card : ℝ) := by
    let P_all := (Nat.floor y).primesLE
    let P_lo := (Nat.floor (y / 4)).primesLE
    let P_res := P_all.filter (fun p : ℕ => y / 4 < (p : ℝ) ∧ p ≠ Z)
    have hsub : P_all ⊆ P_res ∪ (P_lo ∪ {Z}) := by
      intro p hp
      by_cases hZ : p = Z
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_singleton.mpr hZ))
      · by_cases hlt : y / 4 < (p : ℝ)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hlt, hZ⟩)
        · refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
          exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (not_lt.mp hlt), Nat.prime_of_mem_primesLE hp⟩
    have hcard := Finset.card_le_card hsub
    have hu1 := Finset.card_union_le P_res (P_lo ∪ {Z})
    have hu2 := Finset.card_union_le P_lo {Z}
    rw [Finset.card_singleton] at hu2
    rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
    have : P_all.card ≤ P_res.card + P_lo.card + 1 := by omega
    have hR : (P_all.card : ℝ) ≤ (P_res.card : ℝ) + (P_lo.card : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hlog4 : Real.log 4 < 1.4 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hlog_div_pos : 0 < Real.log (y / 4) := by linarith
  have hup_bound : (Nat.primeCounting (Nat.floor (y / 4)) : ℝ) ≤ 0.45 * y / Real.log y := by
    calc (Nat.primeCounting (Nat.floor (y / 4)) : ℝ)
        ≤ (Real.log 4 + 0.1) * (y / 4) / Real.log (y / 4) := hy_up
      _ ≤ 1.5 * (y / 4) / ((5 / 6 : ℝ) * Real.log y) := by
          gcongr; linarith
      _ = 0.45 * y / Real.log y := by field_simp; ring
  have hlow_bound : 0.65 * y / Real.log y ≤ (Nat.primeCounting (Nat.floor y) : ℝ) - 1 := by
    have hlog2 := Real.log_two_gt_d9
    have hnum : 0.65 * y + Real.log y ≤ (y - 1) * Real.log 2 - Real.log (y + 2) := by nlinarith
    have hdiv : (0.65 * y + Real.log y) / Real.log y ≤
        ((y - 1) * Real.log 2 - Real.log (y + 2)) / Real.log y :=
      div_le_div_of_nonneg_right hnum hlog_pos.le
    rw [add_div, div_self hlog_pos.ne'] at hdiv
    linarith
  have h15 : 0.15 * y / Real.log y ≤ 0.65 * y / Real.log y - 0.45 * y / Real.log y := by
    have hdiff : 0.65 * y / Real.log y - 0.45 * y / Real.log y - 0.15 * y / Real.log y =
        0.05 * (y / Real.log y) := by ring
    have hpos : 0 < y / Real.log y := div_pos hy_pos hlog_pos
    linarith
  linarith

private lemma primeCounting_le_six_div_log {u : ℝ} (hu : 16 ≤ u) :
    (Nat.primeCounting (Nat.floor u) : ℝ) ≤ 6 * u / Real.log u := by
  have hu1 : 1 < u := by linarith
  have hlog_pos : 0 < Real.log u := Real.log_pos hu1
  have hpi := Chebyshev.pi_le_log4_mul_div hu1
  have hlog4 : Real.log 4 < 1.4 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    linarith [Real.log_two_lt_d9]
  have hsqrt_log : Real.log √u = Real.log u / 2 := Real.log_sqrt (by linarith)
  have h1 : Real.log 4 * u / Real.log √u ≤ 4 * u / Real.log u := by
    rw [hsqrt_log, div_div_eq_mul_div,
      show Real.log 4 * u * 2 = (2 * Real.log 4) * u by ring]
    gcongr; linarith
  have h2 : √u ≤ 2 * u / Real.log u := by
    have hr := Real.log_le_rpow_div (x := u) (ε := 1 / 2) (by linarith) (by norm_num)
    rw [← Real.sqrt_eq_rpow] at hr
    rw [le_div_iff₀ hlog_pos]
    have hsq : √u * √u = u := Real.mul_self_sqrt (by linarith)
    have hmul : √u * Real.log u ≤ √u * (√u / (1 / 2)) :=
      mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg u)
    have hrhs : √u * (√u / (1 / 2)) = 2 * u := by
      calc √u * (√u / (1 / 2)) = 2 * (√u * √u) := by ring
        _ = 2 * u := by rw [hsq]
    linarith
  calc (Nat.primeCounting (Nat.floor u) : ℝ)
      ≤ Real.log 4 * u / Real.log √u + √u := hpi
    _ ≤ 4 * u / Real.log u + 2 * u / Real.log u := add_le_add h1 h2
    _ = 6 * u / Real.log u := by ring

private lemma kindC_card_le {y z : ℝ} (hy : 64 ≤ y) (hz_lo : y ≤ z)
    (hz_hi : 2 * z ≤ y * Real.log (Real.log y))
    (S0 : Finset ℕ)
    (hS0 : ∀ g ∈ S0, g ∈ Finset.Icc 1 (Nat.floor z) ∧
      ∃ q : ℕ, q.Prime ∧ y / 4 < (q : ℝ) ∧ q ∣ g) :
    (S0.card : ℝ) ≤ 12 * y * (Real.log (Real.log y)) ^ 2 / Real.log y := by
  classical
  let Mmax : ℕ := Nat.floor (4 * z / y)
  have hy_pos : 0 < y := by linarith
  have hz_pos : 0 < z := by linarith
  have hlog_y_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hlog_y4 : Real.log y / 2 ≤ Real.log (y / 4) := by
    rw [Real.log_div hy_pos.ne' (by norm_num)]
    have hlog4 : Real.log 4 ≤ Real.log y / 2 := by
      have h16 : (16 : ℝ) ≤ y := by linarith
      have := Real.log_le_log (by norm_num) h16
      rw [show (16 : ℝ) = 4 ^ (2 : ℕ) by norm_num, Real.log_pow] at this
      norm_num at this
      linarith
    linarith
  have hcover : S0 ⊆ (Finset.Icc 1 Mmax).biUnion
      (fun m => (Nat.floor (z / (m : ℝ))).primesLE.image (fun q => q * m)) := by
    intro g hg
    obtain ⟨hgIcc, q, hq_prime, hq_gt, hq_dvd⟩ := hS0 g hg
    obtain ⟨m, hm_eq⟩ := hq_dvd
    have hg_pos : 0 < g := (Finset.mem_Icc.mp hgIcc).1
    have hg_le : (g : ℝ) ≤ z := (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hgIcc).2
    have hm_pos : 0 < m := by
      by_contra h0; push Not at h0; rw [Nat.le_zero.mp h0, mul_zero] at hm_eq; omega
    have hm_le_M : m ≤ Mmax := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ hy_pos]
      have hqm : (y / 4) * (m : ℝ) < (q : ℝ) * (m : ℝ) :=
        mul_lt_mul_of_pos_right hq_gt (by exact_mod_cast hm_pos)
      have hcast : (q : ℝ) * (m : ℝ) = (g : ℝ) := by exact_mod_cast hm_eq.symm
      linarith
    refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm_pos, hm_le_M⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨q, Nat.mem_primesLE.mpr ⟨Nat.le_floor ?_, hq_prime⟩, hm_eq.symm⟩
    rw [le_div_iff₀ (by exact_mod_cast hm_pos)]
    have hcast : (q : ℝ) * (m : ℝ) = (g : ℝ) := by exact_mod_cast hm_eq.symm
    linarith
  have hcard : (S0.card : ℝ) ≤ ∑ m ∈ Finset.Icc 1 Mmax, (12 * z / Real.log y) := by
    calc (S0.card : ℝ)
        ≤ (((Finset.Icc 1 Mmax).biUnion
            (fun m => (Nat.floor (z / (m : ℝ))).primesLE.image (fun q => q * m))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hcover
      _ ≤ ∑ m ∈ Finset.Icc 1 Mmax,
            (((Nat.floor (z / (m : ℝ))).primesLE.image (fun q => q * m)).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ m ∈ Finset.Icc 1 Mmax, (12 * z / Real.log y) := by
          refine Finset.sum_le_sum fun m hm => ?_
          obtain ⟨hm1, hmM⟩ := Finset.mem_Icc.mp hm
          have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
          have hm_le : (m : ℝ) ≤ 4 * z / y :=
            (Nat.cast_le.mpr hmM).trans (Nat.floor_le (by positivity))
          have hzm_ge : y / 4 ≤ z / (m : ℝ) := by
            rw [div_le_div_iff₀ (by norm_num) hm_pos]
            have := (le_div_iff₀ hy_pos).mp hm_le
            linarith
          have hlog_zm : Real.log y / 2 ≤ Real.log (z / (m : ℝ)) :=
            hlog_y4.trans (Real.log_le_log (by linarith) hzm_ge)
          have hpi := primeCounting_le_six_div_log (show 16 ≤ z / (m : ℝ) by linarith)
          calc (((Nat.floor (z / (m : ℝ))).primesLE.image (fun q => q * m)).card : ℝ)
              ≤ ((Nat.floor (z / (m : ℝ))).primesLE.card : ℝ) := by
                exact_mod_cast Finset.card_image_le
            _ = (Nat.primeCounting (Nat.floor (z / (m : ℝ))) : ℝ) := by
                rw [Nat.primesLE_card_eq_primeCounting]
            _ ≤ 6 * (z / (m : ℝ)) / Real.log (z / (m : ℝ)) := hpi
            _ ≤ 6 * z / (Real.log y / 2) := by
                have hzm_le : z / (m : ℝ) ≤ z := div_le_self (by linarith) (by exact_mod_cast hm1)
                exact div_le_div₀ (by positivity) (by linarith) (by positivity) hlog_zm
            _ = 12 * z / Real.log y := by ring
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hcard
  have hM_le : (Mmax : ℝ) ≤ 4 * z / y := Nat.floor_le (by positivity)
  have hprod : (Mmax : ℝ) * (12 * z / Real.log y) ≤
      12 * y * (Real.log (Real.log y)) ^ 2 / Real.log y := by
    calc (Mmax : ℝ) * (12 * z / Real.log y)
        ≤ (4 * z / y) * (12 * z / Real.log y) := by gcongr
      _ = 12 * ((2 * z) ^ 2 / y) / Real.log y := by field_simp; ring
      _ ≤ 12 * ((y * Real.log (Real.log y)) ^ 2 / y) / Real.log y := by
          gcongr
      _ = 12 * y * (Real.log (Real.log y)) ^ 2 / Real.log y := by field_simp
  exact hcard.trans hprod

/- ### Part 5: Main Erdős–Rankin construction -/

private lemma exists_coprime_mul_mod_eq_one {Q P : ℕ} (hP : 1 < P) (hcop : Nat.Coprime Q P) :
    ∃ u : ℕ, u < P ∧ (Q * u) % P = 1 := by
  have : NeZero P := ⟨by omega⟩
  have : Fact (1 < P) := ⟨hP⟩
  let uZ : ZMod P := (Q : ZMod P)⁻¹
  have hmul : (Q : ZMod P) * uZ = 1 := by
    dsimp [uZ]
    have hu : IsUnit (Q : ZMod P) := (ZMod.isUnit_iff_coprime Q P).mpr hcop
    exact ZMod.mul_inv_of_unit _ hu
  refine ⟨uZ.val, ZMod.val_lt uZ, ?_⟩
  have hval : ((Q * uZ.val : ℕ) : ZMod P) = (1 : ZMod P) := by
    push_cast; simpa [ZMod.natCast_zmod_val] using hmul
  have h1 : (1 : ZMod P).val = 1 := ZMod.val_one P
  have h2 := congrArg ZMod.val hval
  rw [ZMod.val_natCast, h1] at h2
  exact h2

private structure GoodY (c : ℝ) (k M Pk q0 : ℕ) (y : ℝ) : Prop where
  hy64 : 64 ≤ y
  hyeee : Real.exp (Real.exp (Real.exp 1)) ≤ y
  hy_k : ((4 * k + 4 : ℕ) : ℝ) ≤ y
  hy_q0 : (q0 : ℝ) ≤ y
  hW_big : 4 * (M : ℝ) * (q0 : ℝ) * (2 * ((k + 1 : ℕ) : ℝ) * (Pk : ℝ) + 10) ≤
    Real.exp ((Real.log y) ^ (1 / 2 : ℝ))
  herr_half : 16 * ((k + 1 : ℕ) : ℝ) * (Pk : ℝ) * (M : ℝ) * (q0 : ℝ) *
    Real.exp (-((Real.log y) ^ (1 / 2 : ℝ))) ≤ 1 / 2
  hll_c : Real.log (Real.log y) ≤ (c / 2) * Real.log y
  hll_y16 : Real.log (Real.log y) ≤ y / 16
  hk_log : 8 * (k : ℝ) ≤ Real.log y * (Real.log 2) ^ 2
  hsLog240 : 240 ≤ (Real.log y) ^ (1 / 2 : ℝ)
  h2k_log2 : ((2 * k + 2 : ℕ) : ℝ) ≤ (Real.log y) ^ 2 / 2
  hk_res : (k : ℝ) ≤ 0.05 * y / Real.log y
  hsm_bd : 1024 * Real.exp 198 * (Real.log (Real.log y) / 2) *
    ((Real.log y) ^ (1 / 2 : ℝ)) ^ 66 * Real.exp (-((Real.log y) ^ (1 / 2 : ℝ))) ≤
    1 / (100 * Real.log y)
  hC_bd : 48 * Real.exp 66 * (2 : ℝ) ^ 22 * (Real.log (Real.log y)) ^ 24 /
    (Real.log y) ^ (1 / 2 : ℝ) ≤ 1 / 100
  hP3_card : ∀ Z : ℕ, (0.15 : ℝ) * y / Real.log y ≤
    (((Nat.floor y).primesLE.filter (fun p : ℕ => y / 4 < (p : ℝ) ∧ p ≠ Z)).card : ℝ)

private lemma eventually_goodY {c : ℝ} (hc : 0 < c) (k M Pk q0 : ℕ) :
    ∀ᶠ y : ℝ in atTop, GoodY c k M Pk q0 y := by
  have ht_log : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have ht_sqrtlog : Tendsto (fun y : ℝ => (Real.log y) ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp ht_log
  have ht_expsqrt : Tendsto (fun y : ℝ => Real.exp ((Real.log y) ^ (1 / 2 : ℝ))) atTop atTop :=
    Real.tendsto_exp_atTop.comp ht_sqrtlog
  have ht_invexp : Tendsto (fun y : ℝ => Real.exp (-((Real.log y) ^ (1 / 2 : ℝ)))) atTop (nhds 0) := by
    have hcomp : Tendsto (fun y : ℝ => (Real.exp ((Real.log y) ^ (1 / 2 : ℝ)))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp ht_expsqrt
    exact hcomp.congr fun y => (Real.exp_neg _).symm
  have ht_log_div : Tendsto (fun t : ℝ => Real.log t / t) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have ht_loglog_div_log : Tendsto (fun y : ℝ => Real.log (Real.log y) / Real.log y) atTop (nhds 0) :=
    ht_log_div.comp ht_log
  have ht_y_div_log : Tendsto (fun y : ℝ => y / Real.log y) atTop atTop := by
    have hpos : ∀ᶠ y : ℝ in atTop, 0 < Real.log y / y := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
      exact div_pos (Real.log_pos hy) (by linarith)
    have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_log_div hpos)
    exact hinv.congr fun y => inv_div _ _
  have hW_big : ∀ᶠ y : ℝ in atTop,
      4 * (M : ℝ) * (q0 : ℝ) * (2 * ((k + 1 : ℕ) : ℝ) * (Pk : ℝ) + 10) ≤
        Real.exp ((Real.log y) ^ (1 / 2 : ℝ)) :=
    ht_expsqrt.eventually (eventually_ge_atTop _)
  have herr_half : ∀ᶠ y : ℝ in atTop,
      16 * ((k + 1 : ℕ) : ℝ) * (Pk : ℝ) * (M : ℝ) * (q0 : ℝ) *
        Real.exp (-((Real.log y) ^ (1 / 2 : ℝ))) ≤ 1 / 2 := by
    let A0 : ℝ := 16 * ((k + 1 : ℕ) : ℝ) * (Pk : ℝ) * (M : ℝ) * (q0 : ℝ)
    have hlt := (ht_invexp.const_mul A0).eventually
      (eventually_lt_nhds (by norm_num : A0 * 0 < 1 / 2))
    filter_upwards [hlt] with y hy using hy.le
  have hll_c : ∀ᶠ y : ℝ in atTop, Real.log (Real.log y) ≤ (c / 2) * Real.log y := by
    have hlt := ht_loglog_div_log.eventually (eventually_lt_nhds (by positivity : (0 : ℝ) < c / 2))
    filter_upwards [hlt, eventually_gt_atTop (1 : ℝ)] with y hy hy1
    exact (div_le_iff₀ (Real.log_pos hy1)).mp hy.le
  have hll_y16 : ∀ᶠ y : ℝ in atTop, Real.log (Real.log y) ≤ y / 16 := by
    filter_upwards [eventually_ge_atTop (2000 : ℝ)] with y hy
    have h1' : Real.log y ≤ y ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) :=
      Real.log_le_rpow_div (by linarith) (by norm_num)
    have h2' : Real.log (Real.log y) ≤ Real.log y :=
      (Real.log_le_sub_one_of_pos (Real.log_pos (by linarith))).trans (by linarith)
    have hsq : y ^ (1 / 2 : ℝ) ≤ y / 32 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by linarith)]; nlinarith
    linarith
  have hk_log : ∀ᶠ y : ℝ in atTop, 8 * (k : ℝ) ≤ Real.log y * (Real.log 2) ^ 2 := by
    have hlog2 : 0 < (Real.log 2) ^ 2 := pow_pos (Real.log_pos (by norm_num)) 2
    filter_upwards [ht_log.eventually (eventually_ge_atTop (8 * (k : ℝ) / (Real.log 2) ^ 2))] with y hy
    exact (div_le_iff₀ hlog2).mp hy
  have hsLog240 : ∀ᶠ y : ℝ in atTop, 240 ≤ (Real.log y) ^ (1 / 2 : ℝ) :=
    ht_sqrtlog.eventually (eventually_ge_atTop 240)
  have h2k_log2 : ∀ᶠ y : ℝ in atTop, ((2 * k + 2 : ℕ) : ℝ) ≤ (Real.log y) ^ 2 / 2 := by
    filter_upwards [ht_log.eventually (eventually_ge_atTop (((2 * k + 2 : ℕ) : ℝ) + 4))] with y hy
    nlinarith
  have hk_res : ∀ᶠ y : ℝ in atTop, (k : ℝ) ≤ 0.05 * y / Real.log y := by
    filter_upwards [ht_y_div_log.eventually (eventually_ge_atTop (20 * (k : ℝ)))] with y hy
    have : (k : ℝ) ≤ 0.05 * (y / Real.log y) := by linarith
    rwa [← mul_div_assoc] at this
  have hsm_bd : ∀ᶠ y : ℝ in atTop,
      1024 * Real.exp 198 * (Real.log (Real.log y) / 2) * ((Real.log y) ^ (1 / 2 : ℝ)) ^ 66 *
        Real.exp (-((Real.log y) ^ (1 / 2 : ℝ))) ≤ 1 / (100 * Real.log y) := by
    have ht : Tendsto (fun u : ℝ =>
        (1024 * Real.exp 198 * 100) * u ^ 70 * Real.exp (-u)) atTop (nhds 0) := by
      have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 70
      simpa [mul_assoc] using h0.const_mul (1024 * Real.exp 198 * 100)
    have hcomp := ht.comp ht_sqrtlog
    filter_upwards [hcomp.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)),
      eventually_ge_atTop (Real.exp 4)] with y hy hy4
    have hlog4 : 4 ≤ Real.log y := by
      have := Real.log_le_log (Real.exp_pos 4) hy4; rwa [Real.log_exp] at this
    set u : ℝ := (Real.log y) ^ (1 / 2 : ℝ)
    have hu_pos : 0 < u := by positivity
    have hu2 : u ^ 2 = Real.log y := by
      dsimp [u]; rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by linarith)]
    have hll : Real.log (Real.log y) / 2 ≤ u ^ 2 := by
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log y)
      linarith
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 100 * Real.log y)]
    have hpow70 : u ^ 2 * u ^ 66 * u ^ 2 = u ^ 70 := by ring
    calc 1024 * Real.exp 198 * (Real.log (Real.log y) / 2) * u ^ 66 * Real.exp (-u) * (100 * Real.log y)
        = 1024 * Real.exp 198 * (Real.log (Real.log y) / 2) * u ^ 66 * Real.exp (-u) * (100 * u ^ 2) := by
          rw [hu2]
      _ ≤ 1024 * Real.exp 198 * u ^ 2 * u ^ 66 * Real.exp (-u) * (100 * u ^ 2) := by gcongr
      _ = (1024 * Real.exp 198 * 100) * (u ^ 2 * u ^ 66 * u ^ 2) * Real.exp (-u) := by ring
      _ = (1024 * Real.exp 198 * 100) * u ^ 70 * Real.exp (-u) := by rw [hpow70]
      _ ≤ 1 := hy.le
  have hC_bd : ∀ᶠ y : ℝ in atTop,
      48 * Real.exp 66 * (2 : ℝ) ^ 22 * (Real.log (Real.log y)) ^ 24 /
        (Real.log y) ^ (1 / 2 : ℝ) ≤ 1 / 100 := by
    let Kconst : ℝ := 48 * Real.exp 66 * (2 : ℝ) ^ 22 * (100 : ℝ) ^ 24
    have ht_inv : Tendsto (fun y : ℝ => Kconst * (Real.log y) ^ (-(0.26 : ℝ))) atTop (nhds 0) := by
      have h0 : Tendsto (fun t : ℝ => t ^ (-(0.26 : ℝ))) atTop (nhds 0) :=
        tendsto_rpow_neg_atTop (by norm_num)
      simpa using (h0.comp ht_log).const_mul Kconst
    filter_upwards [ht_inv.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 100)),
      eventually_ge_atTop (Real.exp (Real.exp 1))] with y hy hyee
    have hlog_ge : Real.exp 1 ≤ Real.log y := by
      have := Real.log_le_log (Real.exp_pos _) hyee; rwa [Real.log_exp] at this
    have hlog_pos : 0 < Real.log y := (Real.exp_pos 1).trans_le hlog_ge
    have hll_nn : 0 ≤ Real.log (Real.log y) := Real.log_nonneg (by linarith [Real.exp_one_gt_two])
    have hll_le : Real.log (Real.log y) ≤ 100 * (Real.log y) ^ (0.01 : ℝ) := by
      have h := Real.log_le_rpow_div (x := Real.log y) (ε := 0.01) hlog_pos.le (by norm_num)
      have hdiv : (Real.log y) ^ (0.01 : ℝ) / (0.01 : ℝ) = 100 * (Real.log y) ^ (0.01 : ℝ) := by ring
      linarith
    have hpow24 : (Real.log (Real.log y)) ^ 24 ≤ (100 : ℝ) ^ 24 * (Real.log y) ^ (0.24 : ℝ) := by
      calc (Real.log (Real.log y)) ^ 24
          ≤ (100 * (Real.log y) ^ (0.01 : ℝ)) ^ 24 := pow_le_pow_left₀ hll_nn hll_le 24
        _ = (100 : ℝ) ^ 24 * ((Real.log y) ^ (0.01 : ℝ)) ^ (24 : ℕ) := mul_pow _ _ _
        _ = (100 : ℝ) ^ 24 * (Real.log y) ^ (0.24 : ℝ) := by
            rw [← Real.rpow_natCast ((Real.log y) ^ (0.01 : ℝ)) 24,
              ← Real.rpow_mul hlog_pos.le]
            norm_num
    calc 48 * Real.exp 66 * (2 : ℝ) ^ 22 * (Real.log (Real.log y)) ^ 24 / (Real.log y) ^ (1 / 2 : ℝ)
        ≤ 48 * Real.exp 66 * (2 : ℝ) ^ 22 * ((100 : ℝ) ^ 24 * (Real.log y) ^ (0.24 : ℝ)) /
            (Real.log y) ^ (1 / 2 : ℝ) := by gcongr
      _ = Kconst * ((Real.log y) ^ (0.24 : ℝ) / (Real.log y) ^ (1 / 2 : ℝ)) := by dsimp [Kconst]; ring
      _ = Kconst * (Real.log y) ^ (-(0.26 : ℝ)) := by
          rw [← Real.rpow_sub hlog_pos]; norm_num
      _ ≤ 1 / 100 := hy.le
  filter_upwards [eventually_ge_atTop (64 : ℝ),
    eventually_ge_atTop (Real.exp (Real.exp (Real.exp 1))),
    eventually_ge_atTop ((4 * k + 4 : ℕ) : ℝ),
    eventually_ge_atTop (q0 : ℝ),
    hW_big, herr_half, hll_c, hll_y16, hk_log, hsLog240, h2k_log2, hk_res,
    hsm_bd, hC_bd, reserve_primes_eventually] with
    y a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩

private lemma goodY_W_bounds {c : ℝ} {k M Pk q0 : ℕ} {y : ℝ}
    (hG : GoodY c k M Pk q0 y) (hM_pos : 1 ≤ M) (hq0_prime : q0.Prime) :
    let sLog := (Real.log y) ^ (1 / 2 : ℝ)
    let W := Nat.floor (Real.exp sLog)
    0 < y ∧ Real.exp (Real.exp 1) ≤ Real.log y ∧
    Real.exp 1 ≤ Real.log (Real.log y) ∧ 1 ≤ Real.log (Real.log (Real.log y)) ∧
    sLog ^ 2 = Real.log y ∧ Real.exp sLog / 2 ≤ (W : ℝ) ∧
    (W : ℝ) ≤ Real.exp sLog ∧ (W : ℝ) ≤ y / 4 ∧ 8 ≤ W ∧ q0 ≤ W := by
  have hy_pos : 0 < y := by linarith [hG.hy64]
  have hlog_y_ge : Real.exp (Real.exp 1) ≤ Real.log y := by
    have := Real.log_le_log (Real.exp_pos _) hG.hyeee; rwa [Real.log_exp] at this
  have hll_ge : Real.exp 1 ≤ Real.log (Real.log y) := by
    have := Real.log_le_log (Real.exp_pos _) hlog_y_ge; rwa [Real.log_exp] at this
  have hlll_ge : 1 ≤ Real.log (Real.log (Real.log y)) := by
    have := Real.log_le_log (Real.exp_pos 1) hll_ge; rwa [Real.log_exp] at this
  have hlog_y_pos : 0 < Real.log y := (Real.exp_pos _).trans_le hlog_y_ge
  set sLog : ℝ := (Real.log y) ^ (1 / 2 : ℝ)
  have hsLog_sq : sLog ^ 2 = Real.log y := by
    dsimp [sLog]; rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hlog_y_pos.le]
  set W : ℕ := Nat.floor (Real.exp sLog)
  have hW_ge_half : Real.exp sLog / 2 ≤ (W : ℝ) := by
    have h1 : Real.exp sLog - 1 < (W : ℝ) := Nat.sub_one_lt_floor _
    have h2 : 2 ≤ Real.exp sLog := by linarith [Real.add_one_le_exp sLog, hG.hsLog240]
    linarith
  have hW_le_exp : (W : ℝ) ≤ Real.exp sLog := Nat.floor_le (Real.exp_pos _).le
  have hW_le_y4 : (W : ℝ) ≤ y / 4 := by
    have hsub : sLog ≤ Real.log y - 2 := by nlinarith only [hG.hsLog240, hsLog_sq]
    have h4lt : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith only [Real.exp_one_gt_two]
    calc (W : ℝ) ≤ Real.exp sLog := hW_le_exp
      _ ≤ Real.exp (Real.log y - 2) := Real.exp_le_exp.mpr hsub
      _ = y / Real.exp 2 := by rw [Real.exp_sub, Real.exp_log hy_pos]
      _ ≤ y / 4 := div_le_div_of_nonneg_left hy_pos.le (by norm_num) h4lt
  have hW_ge8 : 8 ≤ W := by
    have h40_nat : 40 ≤ 4 * M * q0 * (2 * (k + 1) * Pk + 10) := by
      calc 40 = 4 * 1 * 1 * 10 := by norm_num
        _ ≤ 4 * M * q0 * (2 * (k + 1) * Pk + 10) := by
            gcongr
            · exact hq0_prime.one_le
            · omega
    have h40 : (40 : ℝ) ≤ 4 * (M : ℝ) * (q0 : ℝ) * (2 * ((k + 1 : ℕ) : ℝ) * (Pk : ℝ) + 10) := by
      exact_mod_cast h40_nat
    have : (8 : ℝ) ≤ (W : ℝ) := by linarith [hG.hW_big]
    exact_mod_cast this
  have hq0_le_W : q0 ≤ W := by
    have h4q_nat : 4 * q0 ≤ 4 * M * q0 * (2 * (k + 1) * Pk + 10) := by
      calc 4 * q0 = 4 * 1 * q0 * 1 := by ring
        _ ≤ 4 * M * q0 * (2 * (k + 1) * Pk + 10) := by gcongr; omega
    have h4q : 4 * (q0 : ℝ) ≤ 4 * (M : ℝ) * (q0 : ℝ) * (2 * ((k + 1 : ℕ) : ℝ) * (Pk : ℝ) + 10) := by
      exact_mod_cast h4q_nat
    have : (q0 : ℝ) ≤ (W : ℝ) := by linarith [hG.hW_big]
    exact_mod_cast this
  exact ⟨hy_pos, hlog_y_ge, hll_ge, hlll_ge, hsLog_sq, hW_ge_half, hW_le_exp, hW_le_y4, hW_ge8, hq0_le_W⟩

private lemma build_protected_tuple {c : ℝ} {k M s Pk q0 : ℕ} {β : Fin k → ℝ} {x y z : ℝ}
    (hk : 1 ≤ k) (hβ_mono : Monotone β) (hβ_nn : ∀ i, 0 ≤ β i) (hx : 1 ≤ x)
    (hM_eq : M = Nat.ceil ((1 + β ⟨k - 1, by omega⟩) * x) + 3)
    (hM_le_2s : M ≤ 2 ^ s) (hPk_eq : Pk = 2 ^ s * k.factorial) (hPk_gt1 : 1 < Pk)
    (hq0_prime : q0.Prime) (hq0_cop : Nat.Coprime q0 Pk)
    (hG : GoodY c k M Pk q0 y)
    (hz_lo : ∀ i : Fin k, 2 * y * (1 + (1 + β i) * x) ≤ 2 * z) :
    let W := Nat.floor (Real.exp ((Real.log y) ^ (1 / 2 : ℝ)))
    let C : ℝ := 16 * ((k + 1 : ℕ) : ℝ) * (Pk : ℝ) * (M : ℝ) * (q0 : ℝ)
    ∃ h : Fin k → ℕ,
      StrictMono h ∧
      (∀ i : Fin k, h i % Pk = 1) ∧
      (∀ i : Fin k, 0 < h i ∧ (h i : ℝ) ≤ z) ∧
      (∀ i : Fin k, ∀ p ∈ (h i).primeFactors, p ≤ W) ∧
      (∀ i j : Fin k, i < j → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (h j : ℤ) - (h i : ℤ) → (p : ℝ) ≤ y) ∧
      (∀ i : Fin k, |(h i : ℝ) - (β i * x * y + y)| ≤ C * y * Real.exp (-((Real.log y) ^ (1 / 4 : ℝ)))) := by
  have hM_pos : 1 ≤ M := by omega
  have hM_pos' : 0 < M := by omega
  have hq0_pos : 0 < q0 := hq0_prime.pos
  have hPk_pos : 0 < Pk := by omega
  obtain ⟨hy_pos, hlog_y_ge, _, _, hsLog_sq, hW_ge_half, _, hW_le_y4, _, hq0_le_W⟩ :=
    goodY_W_bounds hG hM_pos hq0_prime
  set sLog : ℝ := (Real.log y) ^ (1 / 2 : ℝ)
  set W : ℕ := Nat.floor (Real.exp sLog)
  let C : ℝ := 16 * ((k + 1 : ℕ) : ℝ) * (Pk : ℝ) * (M : ℝ) * (q0 : ℝ)
  have hC_pos : 0 < C := by dsimp [C]; positivity
  let A' : ℕ := W / (4 * M * q0)
  have hW_large : 8 * (M : ℝ) * (q0 : ℝ) ≤ (W : ℝ) := by
    have hnat : 16 * M * q0 ≤ 4 * M * q0 * (2 * (k + 1) * Pk + 10) := by
      calc 16 * M * q0 = 4 * M * q0 * 4 := by ring
        _ ≤ 4 * M * q0 * (2 * (k + 1) * Pk + 10) := by gcongr; omega
    have hR' : 16 * (M : ℝ) * (q0 : ℝ) ≤
        4 * (M : ℝ) * (q0 : ℝ) * (2 * ((k + 1 : ℕ) : ℝ) * (Pk : ℝ) + 10) := by
      exact_mod_cast hnat
    linarith [hG.hW_big]
  have hA'_pos : 0 < A' := by
    have h4leW : 4 * M * q0 ≤ W := by
      have hR : ((4 * M * q0 : ℕ) : ℝ) ≤ (W : ℝ) := by
        push_cast; nlinarith only [hW_large, hM_pos, hq0_pos]
      exact_mod_cast hR
    exact Nat.div_pos h4leW (by positivity)
  have hA'_ge_real : Real.exp sLog / (16 * (M : ℝ) * (q0 : ℝ)) ≤ (A' : ℝ) := by
    have hdiv : W < A' * (4 * M * q0) + 4 * M * q0 := by
      have hmod := Nat.mod_lt W (show 0 < 4 * M * q0 by positivity)
      have hdm := Nat.div_add_mod W (4 * M * q0)
      dsimp [A']; linarith
    have hR : ((W : ℝ) - (4 * (M : ℝ) * (q0 : ℝ))) / (4 * (M : ℝ) * (q0 : ℝ)) ≤ (A' : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hdivR : (W : ℝ) < (A' : ℝ) * (4 * (M : ℝ) * (q0 : ℝ)) + (4 * (M : ℝ) * (q0 : ℝ)) := by
        exact_mod_cast hdiv
      linarith
    have hden : (0 : ℝ) < 4 * (M : ℝ) * (q0 : ℝ) := by positivity
    calc Real.exp sLog / (16 * (M : ℝ) * (q0 : ℝ))
        ≤ ((W : ℝ) / 2) / (4 * (M : ℝ) * (q0 : ℝ)) := by
          rw [div_div, show (2 : ℝ) * (4 * (M : ℝ) * (q0 : ℝ)) = 8 * (M : ℝ) * (q0 : ℝ) by ring]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [hW_ge_half, hden]
      _ ≤ ((W : ℝ) - 4 * (M : ℝ) * (q0 : ℝ)) / (4 * (M : ℝ) * (q0 : ℝ)) := by
          gcongr; linarith
      _ ≤ (A' : ℝ) := hR
  let B : ℕ := Nat.floor (y / (A' : ℝ))
  have hB_pos : 1 ≤ B := by
    have hA'_le_W : (A' : ℝ) ≤ (W : ℝ) := by exact_mod_cast Nat.div_le_self W _
    have hA'_posR : (0 : ℝ) < (A' : ℝ) := by exact_mod_cast hA'_pos
    exact Nat.le_floor (by rw [Nat.cast_one, one_le_div hA'_posR]; linarith [hG.hy64])
  let rQ : ℕ := Nat.log q0 B
  let Q : ℕ := q0 ^ rQ
  have hQ_pos : 0 < Q := pow_pos hq0_prime.pos rQ
  have hQ_le_B : Q ≤ B := Nat.pow_log_le_self q0 (by omega)
  have hB_lt_qQ : B < q0 * Q := by
    have := Nat.lt_pow_succ_log_self hq0_prime.one_lt B
    simpa [Q, rQ, pow_succ'] using this
  have hQ_le_yA : (Q : ℝ) ≤ y / (A' : ℝ) :=
    (Nat.cast_le.mpr hQ_le_B).trans (Nat.floor_le (by positivity))
  have hyA_lt_2qQ : y / (A' : ℝ) < 2 * (q0 : ℝ) * (Q : ℝ) := by
    have h1 : y / (A' : ℝ) < (B : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (B : ℝ) + 1 ≤ 2 * (B : ℝ) := by
      have : (1 : ℝ) ≤ B := by exact_mod_cast hB_pos
      linarith
    have h3 : (B : ℝ) < (q0 : ℝ) * (Q : ℝ) := by exact_mod_cast hB_lt_qQ
    linarith
  have hQ_cop : Nat.Coprime Q Pk := hq0_cop.pow_left rQ
  obtain ⟨u, hu_lt, hQu⟩ := exists_coprime_mul_mod_eq_one hPk_gt1 hQ_cop
  let t : Fin k → ℝ := fun i => β i * x * y + y
  let base : Fin k → ℕ := fun i => Nat.floor (t i / (Q : ℝ)) + i.1 * Pk
  let dshift : Fin k → ℕ := fun i => (u + Pk - base i % Pk) % Pk
  let m : Fin k → ℕ := fun i => base i + dshift i
  let h : Fin k → ℕ := fun i => Q * m i
  have ht_ge_y : ∀ i : Fin k, y ≤ t i := fun i => by
    dsimp [t]
    have h1 : 0 ≤ β i * x * y := mul_nonneg (mul_nonneg (hβ_nn i) (by linarith)) hy_pos.le
    linarith
  have ht_le_My : ∀ i : Fin k, t i ≤ ((M - 1 : ℕ) : ℝ) * y := fun i => by
    dsimp [t]
    have hi_lt : i.1 < k := i.2
    have hβi : β i ≤ β ⟨k - 1, by omega⟩ :=
      hβ_mono (Fin.le_iff_val_le_val.mpr (show i.1 ≤ k - 1 by omega))
    have hceil : (1 + β ⟨k - 1, by omega⟩) * x ≤ (Nat.ceil ((1 + β ⟨k - 1, by omega⟩) * x) : ℝ) :=
      Nat.le_ceil _
    have hM1 : ((M - 1 : ℕ) : ℝ) = (Nat.ceil ((1 + β ⟨k - 1, by omega⟩) * x) : ℝ) + 2 := by
      rw [show M - 1 = Nat.ceil ((1 + β ⟨k - 1, by omega⟩) * x) + 2 by omega]
      push_cast; ring
    have hcoeff : β i * x + 1 ≤ ((M - 1 : ℕ) : ℝ) := by
      have h1 : β i * x ≤ β ⟨k - 1, by omega⟩ * x := mul_le_mul_of_nonneg_right hβi (by linarith)
      have h2 : β i * x + 1 ≤ (1 + β ⟨k - 1, by omega⟩) * x := by nlinarith only [h1, hx]
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff hy_pos.le
    linarith
  have hdshift_lt : ∀ i : Fin k, dshift i < Pk := fun i => Nat.mod_lt _ (by omega)
  have hm_strictMono : StrictMono m := by
    intro i j hij
    have ht_le : t i ≤ t j := by
      dsimp [t]
      have h1 : β i * x ≤ β j * x := mul_le_mul_of_nonneg_right (hβ_mono hij.le) (by linarith)
      have h2 := mul_le_mul_of_nonneg_right h1 hy_pos.le
      linarith
    have hfl_le : Nat.floor (t i / (Q : ℝ)) ≤ Nat.floor (t j / (Q : ℝ)) :=
      Nat.floor_mono (div_le_div_of_nonneg_right ht_le (by positivity))
    have hi1 : i.1 + 1 ≤ j.1 := hij
    have hdi := hdshift_lt i
    dsimp [m, base]
    nlinarith only [hfl_le, hi1, hdi]
  have hh_strictMono : StrictMono h := fun i j hij =>
    Nat.mul_lt_mul_of_pos_left (hm_strictMono hij) hQ_pos
  have hh_mod_Pk : ∀ i : Fin k, h i % Pk = 1 := fun i => by
    have hm_mod : m i % Pk = u := by
      dsimp [m, dshift]
      have hb_lt : base i % Pk < Pk := Nat.mod_lt _ (by omega)
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hdiv := Nat.div_add_mod (base i) Pk
      have heq : base i + (u + Pk - base i % Pk) = u + Pk * (base i / Pk + 1) := by
        rw [Nat.mul_add, mul_one]; omega
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu_lt]
    dsimp [h]
    rw [Nat.mul_mod, hm_mod, ← Nat.mod_eq_of_lt hu_lt, ← Nat.mul_mod, hQu]
  have hh_exp_sLog : ∀ i : Fin k, |(h i : ℝ) - t i| ≤ C * y * Real.exp (-sLog) := fun i => by
    have hti_nn : 0 ≤ t i / (Q : ℝ) := div_nonneg (hy_pos.le.trans (ht_ge_y i)) (by positivity)
    have hfl_lo : t i / (Q : ℝ) - 1 < (Nat.floor (t i / (Q : ℝ)) : ℝ) := Nat.sub_one_lt_floor _
    have hfl_hi : (Nat.floor (t i / (Q : ℝ)) : ℝ) ≤ t i / (Q : ℝ) := Nat.floor_le hti_nn
    have hm_lo : t i / (Q : ℝ) - 1 ≤ (m i : ℝ) := by
      dsimp [m, base]; push_cast
      have : (0 : ℝ) ≤ (i.1 : ℝ) * (Pk : ℝ) + (dshift i : ℝ) := by positivity
      linarith
    have hm_hi : (m i : ℝ) ≤ t i / (Q : ℝ) + ((k + 1 : ℕ) : ℝ) * (Pk : ℝ) := by
      have hi_lt : i.1 < k := i.2
      have hdi : dshift i < Pk := hdshift_lt i
      have h1R : (i.1 : ℝ) * (Pk : ℝ) + (dshift i : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (Pk : ℝ) := by
        exact_mod_cast (show i.1 * Pk + dshift i ≤ (k + 1) * Pk by nlinarith only [hi_lt, hdi])
      dsimp [m, base]; push_cast at h1R ⊢; linarith
    have hQ_posR : (0 : ℝ) < Q := by exact_mod_cast hQ_pos
    have hdiff_le : |(h i : ℝ) - t i| ≤ ((k + 1 : ℕ) : ℝ) * (Pk : ℝ) * (Q : ℝ) := by
      rw [abs_le]
      have hcast : (h i : ℝ) = (Q : ℝ) * (m i : ℝ) := by exact_mod_cast rfl
      rw [hcast]
      have hmul_lo := mul_le_mul_of_nonneg_left hm_lo hQ_posR.le
      have hmul_hi := mul_le_mul_of_nonneg_left hm_hi hQ_posR.le
      rw [mul_sub, mul_div_cancel₀ _ hQ_posR.ne', mul_one] at hmul_lo
      rw [mul_add, mul_div_cancel₀ _ hQ_posR.ne'] at hmul_hi
      have hkp : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (Pk : ℝ) := by
        exact_mod_cast (show 1 ≤ (k + 1) * Pk by nlinarith only [hPk_gt1])
      have h1 : (Q : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (Pk : ℝ) * (Q : ℝ) := by
        nlinarith only [hkp, hQ_posR]
      constructor <;> linarith
    have hQ_bd : (Q : ℝ) ≤ 16 * (M : ℝ) * (q0 : ℝ) * y * Real.exp (-sLog) := by
      calc (Q : ℝ) ≤ y / (A' : ℝ) := hQ_le_yA
        _ ≤ y / (Real.exp sLog / (16 * (M : ℝ) * (q0 : ℝ))) := by gcongr
        _ = 16 * (M : ℝ) * (q0 : ℝ) * y * Real.exp (-sLog) := by
            rw [Real.exp_neg]; field_simp
    calc |(h i : ℝ) - t i|
        ≤ ((k + 1 : ℕ) : ℝ) * (Pk : ℝ) * (Q : ℝ) := hdiff_le
      _ ≤ ((k + 1 : ℕ) : ℝ) * (Pk : ℝ) * (16 * (M : ℝ) * (q0 : ℝ) * y * Real.exp (-sLog)) := by gcongr
      _ = C * y * Real.exp (-sLog) := by dsimp [C]; ring
  have hh_approx : ∀ i : Fin k,
      |(h i : ℝ) - t i| ≤ C * y * Real.exp (-((Real.log y) ^ (1 / 4 : ℝ))) := fun i => by
    have hlog_ge1 : 1 ≤ Real.log y := by
      linarith [Real.exp_one_gt_two, hlog_y_ge, Real.add_one_le_exp (Real.exp 1)]
    have hexp_le : Real.exp (-sLog) ≤ Real.exp (-((Real.log y) ^ (1 / 4 : ℝ))) := by
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      dsimp [sLog]
      exact Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by norm_num)
    exact (hh_exp_sLog i).trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
  have hh_half : ∀ i : Fin k, |(h i : ℝ) - t i| ≤ y / 2 := fun i => by
    calc |(h i : ℝ) - t i|
        ≤ C * y * Real.exp (-sLog) := hh_exp_sLog i
      _ = (16 * ((k + 1 : ℕ) : ℝ) * (Pk : ℝ) * (M : ℝ) * (q0 : ℝ) * Real.exp (-sLog)) * y := by
          dsimp [C]; ring
      _ ≤ (1 / 2) * y := mul_le_mul_of_nonneg_right hG.herr_half hy_pos.le
      _ = y / 2 := by ring
  have hh_bounds : ∀ i : Fin k, 0 < h i ∧ (h i : ℝ) ≤ z := fun i => by
    have habs := abs_le.mp (hh_half i)
    have hti_lo := ht_ge_y i
    have hti_hi : t i + y ≤ z := by have hz := hz_lo i; dsimp [t]; nlinarith only [hz, hx, hy_pos]
    have hhi_pos : (0 : ℝ) < (h i : ℝ) := by linarith
    exact ⟨by exact_mod_cast hhi_pos, by linarith⟩
  have hh_smooth : ∀ i : Fin k, ∀ p ∈ (h i).primeFactors, p ≤ W := fun i p hp => by
    have hpdvd : p ∣ Q * m i := Nat.dvd_of_mem_primeFactors hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    rcases hp_prime.dvd_mul.mp hpdvd with hQ | hm_dvd
    · have : p = q0 := (Nat.prime_dvd_prime_iff_eq hp_prime hq0_prime).mp (hp_prime.dvd_of_dvd_pow hQ)
      exact this ▸ hq0_le_W
    · have hm_pos : 0 < m i := by
        have := (hh_bounds i).1; dsimp [h] at this; exact Nat.pos_of_mul_pos_left this
      have hp_le_m : p ≤ m i := Nat.le_of_dvd hm_pos hm_dvd
      have hm_le_W : (m i : ℝ) ≤ (W : ℝ) := by
        have hti := ht_le_My i
        have hQ_posR : (0 : ℝ) < Q := by exact_mod_cast hQ_pos
        have hdiv_lt : t i / (Q : ℝ) ≤ 2 * (M : ℝ) * (q0 : ℝ) * (A' : ℝ) := by
          have h1 : t i / (Q : ℝ) ≤ (M : ℝ) * y / (Q : ℝ) := by
            have hM1 : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
            gcongr; exact hti.trans (mul_le_mul_of_nonneg_right hM1 hy_pos.le)
          have h2 : y / (Q : ℝ) ≤ 2 * (q0 : ℝ) * (A' : ℝ) := by
            have hA'p : (0 : ℝ) < A' := by exact_mod_cast hA'_pos
            rw [div_le_iff₀ hQ_posR]
            have := (div_lt_iff₀ hA'p).mp hyA_lt_2qQ
            linarith
          calc t i / (Q : ℝ) ≤ (M : ℝ) * (y / (Q : ℝ)) := by rw [← mul_div_assoc]; exact h1
            _ ≤ (M : ℝ) * (2 * (q0 : ℝ) * (A' : ℝ)) := mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = 2 * (M : ℝ) * (q0 : ℝ) * (A' : ℝ) := by ring
        have hA'_le : 2 * (M : ℝ) * (q0 : ℝ) * (A' : ℝ) ≤ (W : ℝ) / 2 := by
          have hnat : 4 * M * q0 * A' ≤ W := Nat.mul_div_le W (4 * M * q0)
          have hR : (4 * (M : ℝ) * (q0 : ℝ) * (A' : ℝ)) ≤ (W : ℝ) := by exact_mod_cast hnat
          linarith
        have hti_nn : 0 ≤ t i / (Q : ℝ) := div_nonneg (hy_pos.le.trans (ht_ge_y i)) (by positivity)
        have hfl_le : (Nat.floor (t i / (Q : ℝ)) : ℝ) ≤ (W : ℝ) / 2 :=
          (Nat.floor_le hti_nn).trans (hdiv_lt.trans hA'_le)
        have hkp_le : ((k + 1 : ℕ) : ℝ) * (Pk : ℝ) ≤ (W : ℝ) / 2 := by
          have h2 : 4 * (k + 1) * Pk ≤ 4 * M * q0 * (2 * (k + 1) * Pk + 10) := by
            calc 4 * (k + 1) * Pk = 4 * 1 * 1 * ((k + 1) * Pk) := by ring
              _ ≤ 4 * M * q0 * (2 * (k + 1) * Pk + 10) := by
                  gcongr
                  · exact hq0_prime.one_le
                  · rw [mul_assoc]; omega
          have h2R : 4 * ((k + 1 : ℕ) : ℝ) * (Pk : ℝ) ≤
              4 * (M : ℝ) * (q0 : ℝ) * (2 * ((k + 1 : ℕ) : ℝ) * (Pk : ℝ) + 10) := by exact_mod_cast h2
          linarith [hG.hW_big]
        have hi_lt : i.1 < k := i.2
        have hdi : dshift i < Pk := hdshift_lt i
        have htail : (i.1 : ℝ) * (Pk : ℝ) + (dshift i : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (Pk : ℝ) := by
          exact_mod_cast (show i.1 * Pk + dshift i ≤ (k + 1) * Pk by nlinarith only [hi_lt, hdi])
        dsimp [m, base]; push_cast; linarith
      exact hp_le_m.trans (by exact_mod_cast hm_le_W)
  have hh_diff_smooth : ∀ i j : Fin k, i < j → ∀ p : ℕ, p.Prime →
      (p : ℤ) ∣ (h j : ℤ) - (h i : ℤ) → (p : ℝ) ≤ y := by
    intro i j hij p hp_prime hdvdZ
    have hij_lt : h i < h j := hh_strictMono hij
    have hdvdN : p ∣ h j - h i := by
      have hcast : ((h j - h i : ℕ) : ℤ) = (h j : ℤ) - (h i : ℤ) := Nat.cast_sub hij_lt.le
      rw [← hcast] at hdvdZ
      exact Int.natCast_dvd_natCast.mp hdvdZ
    by_cases hp2 : p = 2
    · subst hp2; norm_num; linarith [hG.hy64]
    · have hcop2 : Nat.Coprime p (2 ^ s) :=
        ((Nat.Prime.coprime_iff_not_dvd hp_prime).mpr (fun hd =>
          hp2 ((Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp hd))).pow_right s
      have h2s_dvd_Pk : 2 ^ s ∣ Pk := by rw [hPk_eq]; exact dvd_mul_right _ _
      have h2s_dvd_diff : 2 ^ s ∣ h j - h i := by
        have hPk_dvd : Pk ∣ h j - h i := by
          have h1 := Nat.div_add_mod (h j) Pk
          have h2 := Nat.div_add_mod (h i) Pk
          rw [hh_mod_Pk j] at h1
          rw [hh_mod_Pk i] at h2
          refine ⟨h j / Pk - h i / Pk, ?_⟩
          rw [Nat.mul_sub]; omega
        exact h2s_dvd_Pk.trans hPk_dvd
      have hmul_dvd : p * 2 ^ s ∣ h j - h i := hcop2.mul_dvd_of_dvd_of_dvd hdvdN h2s_dvd_diff
      have hle_diff : p * 2 ^ s ≤ h j - h i := Nat.le_of_dvd (by omega) hmul_dvd
      have hhj_le : (h j : ℝ) ≤ (M : ℝ) * y := by
        have habs := (abs_le.mp (hh_half j)).2
        have ht := ht_le_My j
        have hM1 : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by
          rw [Nat.cast_sub hM_pos, Nat.cast_one]; ring
        nlinarith only [habs, ht, hM1, hy_pos]
      have hle_R : (p : ℝ) * ((2 ^ s : ℕ) : ℝ) ≤ ((2 ^ s : ℕ) : ℝ) * y := by
        calc (p : ℝ) * ((2 ^ s : ℕ) : ℝ)
            ≤ ((h j - h i : ℕ) : ℝ) := by exact_mod_cast hle_diff
          _ ≤ (h j : ℝ) := by exact_mod_cast Nat.sub_le (h j) (h i)
          _ ≤ (M : ℝ) * y := hhj_le
          _ ≤ ((2 ^ s : ℕ) : ℝ) * y := mul_le_mul_of_nonneg_right (by exact_mod_cast hM_le_2s) hy_pos.le
      have h2s_pos : (0 : ℝ) < ((2 ^ s : ℕ) : ℝ) := by positivity
      nlinarith only [hle_R, h2s_pos]
  exact ⟨h, hh_strictMono, hh_mod_Pk, hh_bounds, hh_smooth, hh_diff_smooth, hh_approx⟩

private noncomputable def P0Set (y : ℝ) (Z : ℕ) : Finset ℕ :=
  (Nat.floor (Real.exp ((Real.log y) ^ (1 / 2 : ℝ)))).primesLE.filter
    (fun p : ℕ => Nat.floor ((Real.log y) ^ 2) < p ∧ p ≠ Z)

open Classical in
private noncomputable def S0Set {k : ℕ} (y z : ℝ) (h : Fin k → ℕ) : Finset ℕ :=
  (Finset.Icc 1 (Nat.floor z)).filter
    (fun g => (∀ i : Fin k, h i ≠ g) ∧ ∃ q : ℕ, q.Prime ∧ y / 4 < (q : ℝ) ∧ q ∣ g)

private lemma sieve_kindC_survivors {c : ℝ} {k M Pk q0 : ℕ} {y z : ℝ} {Z : ℕ}
    (hM_pos : 1 ≤ M) (hq0_prime : q0.Prime) (hG : GoodY c k M Pk q0 y)
    (hz_ge_y : y ≤ z) (hz_hi' : 2 * z ≤ y * Real.log (Real.log y))
    (hlog_z_le : Real.log z ≤ 2 * Real.log y)
    (h : Fin k → ℕ) (hh_bounds : ∀ i : Fin k, 0 < h i ∧ (h i : ℝ) ≤ z) :
    ∃ ω : P0Set y Z → ℕ,
      (∀ p : P0Set y Z, ω p < p.1 ∧ ∀ i : Fin k, ¬ p.1 ∣ h i + ω p) ∧
      ((((S0Set y z h).filter (fun g => ∀ p : P0Set y Z, ¬ p.1 ∣ g + ω p)).card : ℝ) ≤
        0.01 * y / Real.log y) := by
  classical
  obtain ⟨hy_pos, hlog_y_ge, hll_ge, _, hsLog_sq, hW_ge_half, _, _, hW_ge8, _⟩ :=
    goodY_W_bounds hG hM_pos hq0_prime
  have hlog_y_pos : 0 < Real.log y := (Real.exp_pos _).trans_le hlog_y_ge
  have hll_pos : 0 < Real.log (Real.log y) := (Real.exp_pos 1).trans_le hll_ge
  set sLog : ℝ := (Real.log y) ^ (1 / 2 : ℝ)
  have hsLog_pos : 0 < sLog := by positivity
  have hlog_ge_240 : 240 ≤ Real.log y := by nlinarith only [hG.hsLog240, hsLog_sq]
  set W : ℕ := Nat.floor (Real.exp sLog)
  set L_nat : ℕ := Nat.floor ((Real.log y) ^ 2)
  have hL_ge4 : 4 ≤ L_nat := Nat.le_floor (by norm_num; nlinarith only [hlog_ge_240])
  have hL_ge_2k : 2 * k + 2 < L_nat := by
    have h2 : (Real.log y) ^ 2 - 1 < (L_nat : ℝ) := Nat.sub_one_lt_floor _
    have hlog_sq_big : 10 ≤ (Real.log y) ^ 2 := by nlinarith only [hlog_ge_240]
    have hR : ((2 * k + 2 : ℕ) : ℝ) < (L_nat : ℝ) := by linarith [hG.h2k_log2]
    exact_mod_cast hR
  have hL_ge_half : (Real.log y) ^ 2 / 2 ≤ (L_nat : ℝ) := by
    have h2 : (Real.log y) ^ 2 - 1 < (L_nat : ℝ) := Nat.sub_one_lt_floor _
    have hlog_sq_big : 10 ≤ (Real.log y) ^ 2 := by nlinarith only [hlog_ge_240]
    linarith
  have hL_le_W : L_nat ≤ W := by
    have hexp5 : sLog ^ 5 / (Nat.factorial 5 : ℝ) ≤ Real.exp sLog :=
      Real.pow_div_factorial_le_exp sLog hsLog_pos.le 5
    have hs4 : sLog ^ 4 = (Real.log y) ^ 2 := by
      rw [show sLog ^ 4 = (sLog ^ 2) ^ 2 by ring, hsLog_sq]
    have hfact5 : (Nat.factorial 5 : ℝ) = 120 := by norm_num [Nat.factorial]
    have h1 : (Real.log y) ^ 2 ≤ Real.exp sLog / 2 := by
      rw [hfact5] at hexp5
      have h54 : 2 * sLog ^ 4 ≤ sLog ^ 5 / 120 := by
        have : sLog ^ 5 = sLog * sLog ^ 4 := by ring
        rw [this]; nlinarith only [hG.hsLog240, pow_nonneg hsLog_pos.le 4]
      linarith
    have hL_le_R : (L_nat : ℝ) ≤ (W : ℝ) := (Nat.floor_le (by positivity)).trans (by linarith)
    exact_mod_cast hL_le_R
  let P0 := P0Set y Z
  let S0 := S0Set y z h
  have hP0_props : ∀ p ∈ P0, p.Prime ∧ 2 * k + 2 < p := fun p hp => by
    obtain ⟨hpW, hpL, _⟩ := Finset.mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primesLE hpW, by omega⟩
  have hP0_prod_le : ∏ p ∈ P0, (1 - (p : ℝ)⁻¹) ≤
      2 * Real.exp 66 * (2 * Real.log (Real.log y)) ^ 22 / sLog := by
    let P_hi := W.primesLE.filter (fun p : ℕ => L_nat < p)
    have hW_split : ∏ p ∈ W.primesLE, (1 - (p : ℝ)⁻¹) =
        (∏ p ∈ L_nat.primesLE, (1 - (p : ℝ)⁻¹)) * (∏ p ∈ P_hi, (1 - (p : ℝ)⁻¹)) := by
      have h1 := (Finset.prod_filter_mul_prod_filter_not W.primesLE (fun p : ℕ => p ≤ L_nat)
        (fun p => (1 - (p : ℝ)⁻¹))).symm
      rw [h1]
      congr 1
      · refine Finset.prod_congr ?_ (fun _ _ => rfl)
        ext p; simp only [Finset.mem_filter, Nat.mem_primesLE]
        exact ⟨fun ⟨⟨_, hp⟩, hle⟩ => ⟨hle, hp⟩, fun ⟨hle, hp⟩ => ⟨⟨hle.trans hL_le_W, hp⟩, hle⟩⟩
      · refine Finset.prod_congr ?_ (fun _ _ => rfl)
        ext p; simp only [P_hi, Finset.mem_filter, not_le]
    have hP0_nn : 0 ≤ ∏ p ∈ P0, (1 - (p : ℝ)⁻¹) :=
      Finset.prod_nonneg fun p hp => by
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP0_props p hp).1.two_le
        linarith [inv_le_half_of_two_le hp2]
    have hPhi_ge : (1 / 2 : ℝ) * ∏ p ∈ P0, (1 - (p : ℝ)⁻¹) ≤ ∏ p ∈ P_hi, (1 - (p : ℝ)⁻¹) := by
      by_cases hZin : Z ∈ P_hi
      · have hP0_eq : P0 = P_hi.erase Z := by
          ext p; simp only [P0, P0Set, P_hi, Finset.mem_filter, Finset.mem_erase]; tauto
        have hmul := Finset.mul_prod_erase P_hi (fun p => (1 - (p : ℝ)⁻¹)) hZin
        rw [← hP0_eq] at hmul
        have hZ2 : (2 : ℝ) ≤ Z := by
          exact_mod_cast Nat.two_le_of_mem_primesLE (Finset.mem_filter.mp hZin).1
        have hZ12 : (1 / 2 : ℝ) ≤ 1 - (Z : ℝ)⁻¹ := by linarith [inv_le_half_of_two_le hZ2]
        rw [← hmul]
        exact mul_le_mul_of_nonneg_right hZ12 hP0_nn
      · have hP0_eq : P0 = P_hi := by
          ext p; simp only [P0, P0Set, P_hi, Finset.mem_filter]
          refine ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, fun heq => hZin ?_⟩⟩
          subst heq; exact Finset.mem_filter.mpr ⟨h1, h2⟩
        rw [hP0_eq] at hP0_nn ⊢; linarith
    have hW_up : ∏ p ∈ W.primesLE, (1 - (p : ℝ)⁻¹) ≤ 1 / sLog := by
      have h1 := prod_one_sub_inv_primesLE_le (show 2 ≤ W by omega)
      have h2 : sLog ≤ Real.log ((W + 1 : ℕ) : ℝ) := by
        have hexp : Real.exp sLog < ((W + 1 : ℕ) : ℝ) := by
          push_cast; exact Nat.lt_floor_add_one _
        have hlt := Real.log_lt_log (Real.exp_pos _) hexp
        rw [Real.log_exp] at hlt
        exact hlt.le
      exact h1.trans (one_div_le_one_div_of_le hsLog_pos h2)
    have hL_low : Real.exp (-66) / (2 * Real.log (Real.log y)) ^ 22 ≤
        ∏ p ∈ L_nat.primesLE, (1 - (p : ℝ)⁻¹) := by
      have h1 := prod_one_sub_inv_primesLE_ge hL_ge4
      have hlogL : Real.log (L_nat : ℝ) ≤ 2 * Real.log (Real.log y) := by
        have hL_le : (L_nat : ℝ) ≤ (Real.log y) ^ 2 := Nat.floor_le (by positivity)
        have := Real.log_le_log (by exact_mod_cast (show 0 < L_nat by omega)) hL_le
        rw [Real.log_pow] at this
        norm_num at this
        exact this
      have hlogL_pos : 0 < Real.log (L_nat : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < L_nat by omega))
      calc Real.exp (-66) / (2 * Real.log (Real.log y)) ^ 22
          ≤ Real.exp (-66) / (Real.log (L_nat : ℝ)) ^ 22 := by gcongr
        _ ≤ ∏ p ∈ L_nat.primesLE, (1 - (p : ℝ)⁻¹) := h1
    have hL_pos : 0 < Real.exp (-66) / (2 * Real.log (Real.log y)) ^ 22 := by positivity
    have hcomb : (1 / 2 : ℝ) * (Real.exp (-66) / (2 * Real.log (Real.log y)) ^ 22) *
        ∏ p ∈ P0, (1 - (p : ℝ)⁻¹) ≤ 1 / sLog := by
      calc (1 / 2 : ℝ) * (Real.exp (-66) / (2 * Real.log (Real.log y)) ^ 22) *
            ∏ p ∈ P0, (1 - (p : ℝ)⁻¹)
          = (Real.exp (-66) / (2 * Real.log (Real.log y)) ^ 22) *
              ((1 / 2 : ℝ) * ∏ p ∈ P0, (1 - (p : ℝ)⁻¹)) := by ring
        _ ≤ (∏ p ∈ L_nat.primesLE, (1 - (p : ℝ)⁻¹)) * (∏ p ∈ P_hi, (1 - (p : ℝ)⁻¹)) :=
            mul_le_mul hL_low hPhi_ge (by positivity) (hL_pos.le.trans hL_low)
        _ = ∏ p ∈ W.primesLE, (1 - (p : ℝ)⁻¹) := hW_split.symm
        _ ≤ 1 / sLog := hW_up
    have hden_pos : 0 < (1 / 2 : ℝ) * (Real.exp (-66) / (2 * Real.log (Real.log y)) ^ 22) := by positivity
    have hdiv := (le_div_iff₀' hden_pos).mpr hcomb
    calc ∏ p ∈ P0, (1 - (p : ℝ)⁻¹)
        ≤ (1 / sLog) / ((1 / 2 : ℝ) * (Real.exp (-66) / (2 * Real.log (Real.log y)) ^ 22)) := hdiv
      _ = 2 * Real.exp 66 * (2 * Real.log (Real.log y)) ^ 22 / sLog := by
          rw [Real.exp_neg]; field_simp
  have hbad_bound : ∀ g ∈ S0,
      (∏ p ∈ P0.filter (fun p => ∃ i : Fin k, p ∣ Int.natAbs ((g : ℤ) - (h i : ℤ))),
        (1 - (p : ℝ)⁻¹)⁻¹) ≤ 2 := by
    intro g hg
    dsimp only [S0, S0Set] at hg
    let Bg := P0.filter (fun p => ∃ i : Fin k, p ∣ Int.natAbs ((g : ℤ) - (h i : ℤ)))
    let Dg : ℕ := ∏ i : Fin k, Int.natAbs ((g : ℤ) - (h i : ℤ))
    have hg_Icc := (Finset.mem_filter.mp hg).1
    have hg_ne := (Finset.mem_filter.mp hg).2.1
    have hDg_pos : 0 < Dg := by
      refine Finset.prod_pos fun i _ => Int.natAbs_pos.mpr ?_
      intro h0
      have : (g : ℤ) = (h i : ℤ) := sub_eq_zero.mp h0
      exact hg_ne i (by exact_mod_cast this.symm)
    have hDg_le : (Dg : ℝ) ≤ z ^ k := by
      have hterm : ∀ i : Fin k, (Int.natAbs ((g : ℤ) - (h i : ℤ)) : ℝ) ≤ z := fun i => by
        have hg_le : (g : ℝ) ≤ z := (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hg_Icc).2
        have hh_le : (h i : ℝ) ≤ z := (hh_bounds i).2
        have hle_max : Int.natAbs ((g : ℤ) - (h i : ℤ)) ≤ max g (h i) := by omega
        calc (Int.natAbs ((g : ℤ) - (h i : ℤ)) : ℝ)
            ≤ ((max g (h i) : ℕ) : ℝ) := by exact_mod_cast hle_max
          _ = max (g : ℝ) (h i : ℝ) := Nat.cast_max g (h i)
          _ ≤ z := max_le hg_le hh_le
      calc (Dg : ℝ) = ∏ i : Fin k, (Int.natAbs ((g : ℤ) - (h i : ℤ)) : ℝ) := by
            dsimp [Dg]; push_cast; rfl
        _ ≤ ∏ _i : Fin k, z := Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun i _ => hterm i)
        _ = z ^ k := by simp
    have hprod_dvd : (∏ p ∈ Bg, p) ∣ Dg := by
      refine Finset.prod_primes_dvd Dg (fun p hp => (hP0_props p (Finset.mem_filter.mp hp).1).1.prime) ?_
      intro p hp
      obtain ⟨_, i, hi⟩ := Finset.mem_filter.mp hp
      exact hi.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    have h2pow : (2 : ℝ) ^ Bg.card ≤ z ^ k := by
      have h1 : 2 ^ Bg.card ≤ ∏ p ∈ Bg, p := by
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod' fun p hp => (hP0_props p (Finset.mem_filter.mp hp).1).1.two_le
      have h2 : ∏ p ∈ Bg, p ≤ Dg := Nat.le_of_dvd hDg_pos hprod_dvd
      calc (2 : ℝ) ^ Bg.card ≤ ((∏ p ∈ Bg, p : ℕ) : ℝ) := by exact_mod_cast h1
        _ ≤ (Dg : ℝ) := by exact_mod_cast h2
        _ ≤ z ^ k := hDg_le
    have hBg_card : (Bg.card : ℝ) ≤ 2 * (k : ℝ) * Real.log y / Real.log 2 := by
      have hlog := Real.log_le_log (by positivity) h2pow
      rw [Real.log_pow, Real.log_pow] at hlog
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      rw [le_div_iff₀ hlog2]
      nlinarith only [hlog, hlog_z_le, Nat.cast_nonneg (α := ℝ) k]
    have hprod_exp : ∏ p ∈ Bg, (1 - (p : ℝ)⁻¹)⁻¹ ≤
        Real.exp ((Bg.card : ℝ) * (4 / (Real.log y) ^ 2)) := by
      calc ∏ p ∈ Bg, (1 - (p : ℝ)⁻¹)⁻¹
          ≤ ∏ _p ∈ Bg, Real.exp (4 / (Real.log y) ^ 2) := by
            refine Finset.prod_le_prod (fun p hp => ?_) fun p hp => ?_
            · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP0_props p (Finset.mem_filter.mp hp).1).1.two_le
              exact inv_nonneg.mpr (by linarith [inv_le_half_of_two_le hp2])
            · have hp_gtL : L_nat < p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
              have hp_ge : (Real.log y) ^ 2 / 2 ≤ (p : ℝ) :=
                hL_ge_half.trans (by exact_mod_cast hp_gtL.le)
              have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP0_props p (Finset.mem_filter.mp hp).1).1.two_le
              have hinv : (p : ℝ)⁻¹ ≤ 2 / (Real.log y) ^ 2 := by
                rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
                linarith
              calc (1 - (p : ℝ)⁻¹)⁻¹
                  ≤ Real.exp (2 * (p : ℝ)⁻¹) :=
                    inv_one_sub_le_exp_two_mul (by positivity) (inv_le_half_of_two_le hp2)
                _ ≤ Real.exp (4 / (Real.log y) ^ 2) := Real.exp_le_exp.mpr (by
                    have h4 : 4 / (Real.log y) ^ 2 = 2 * (2 / (Real.log y) ^ 2) := by ring
                    linarith)
        _ = (Real.exp (4 / (Real.log y) ^ 2)) ^ Bg.card := Finset.prod_const _
        _ = Real.exp ((Bg.card : ℝ) * (4 / (Real.log y) ^ 2)) := (Real.exp_nat_mul _ _).symm
    have hexp_le2 : Real.exp ((Bg.card : ℝ) * (4 / (Real.log y) ^ 2)) ≤ 2 := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      refine Real.exp_le_exp.mpr ?_
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      calc (Bg.card : ℝ) * (4 / (Real.log y) ^ 2)
          ≤ (2 * (k : ℝ) * Real.log y / Real.log 2) * (4 / (Real.log y) ^ 2) := by gcongr
        _ = 8 * (k : ℝ) / (Real.log y * Real.log 2) := by field_simp; ring
        _ ≤ Real.log 2 := by
            rw [div_le_iff₀ (mul_pos hlog_y_pos hlog2)]
            nlinarith only [hG.hk_log]
    exact hprod_exp.trans hexp_le2
  obtain ⟨ω, hω_ok, hω_card⟩ := sieve_first_moment h P0 S0 hP0_props
    (fun g hg => by dsimp only [S0, S0Set] at hg; exact (Finset.mem_filter.mp hg).2.1) hbad_bound
  have hS0_le : (S0.card : ℝ) ≤ 12 * y * (Real.log (Real.log y)) ^ 2 / Real.log y :=
    kindC_card_le hG.hy64 hz_ge_y hz_hi' S0 (fun g hg => by
      dsimp only [S0, S0Set] at hg
      obtain ⟨h1, _, h2⟩ := Finset.mem_filter.mp hg
      exact ⟨h1, h2⟩)
  refine ⟨ω, hω_ok, ?_⟩
  have hP0_nn : 0 ≤ ∏ p ∈ P0, (1 - (p : ℝ)⁻¹) :=
    Finset.prod_nonneg fun p hp => by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP0_props p hp).1.two_le
      linarith [inv_le_half_of_two_le hp2]
  calc ((S0.filter (fun g => ∀ p : P0, ¬ p.1 ∣ g + ω p)).card : ℝ)
      ≤ (S0.card : ℝ) * 2 * ∏ p ∈ P0, (1 - (p : ℝ)⁻¹) := hω_card
    _ ≤ (12 * y * (Real.log (Real.log y)) ^ 2 / Real.log y) * 2 *
          (2 * Real.exp 66 * (2 * Real.log (Real.log y)) ^ 22 / sLog) := by gcongr
    _ = (48 * Real.exp 66 * (2 : ℝ) ^ 22 * (Real.log (Real.log y)) ^ 24 / sLog) *
          (y / Real.log y) := by rw [mul_pow]; ring
    _ ≤ (1 / 100 : ℝ) * (y / Real.log y) := mul_le_mul_of_nonneg_right hG.hC_bd (by positivity)
    _ = 0.01 * y / Real.log y := by ring

private lemma build_covering {c : ℝ} {k M s Pk q0 : ℕ} {y z : ℝ} {Z : ℕ}
    (hc : 0 < c) (hM_pos : 1 ≤ M) (hPk_eq : Pk = 2 ^ s * k.factorial) (hq0_prime : q0.Prime)
    (hG : GoodY c k M Pk q0 y)
    (hz_ge_2y : 2 * y ≤ z) (hz_hi' : 2 * z ≤ y * Real.log (Real.log y))
    (hlog_z_le : Real.log z ≤ 2 * Real.log y)
    (hZ : Z = 1 ∨ (Z.Prime ∧ c * Real.log z ≤ (Z : ℝ)))
    (h : Fin k → ℕ) (hh_mod_Pk : ∀ i : Fin k, h i % Pk = 1)
    (hh_bounds : ∀ i : Fin k, 0 < h i ∧ (h i : ℝ) ≤ z)
    (hh_smooth : ∀ i : Fin k, ∀ p ∈ (h i).primeFactors,
      p ≤ Nat.floor (Real.exp ((Real.log y) ^ (1 / 2 : ℝ)))) :
    ∃ a : ℕ → ℕ,
      (∀ p : ℕ, p.Prime → ∃ r : ℕ, ∀ i : Fin k, ¬ p ∣ h i + r) ∧
      (∀ g : ℕ, 0 < g → (g : ℝ) ≤ z →
        ((∃ i : Fin k, h i = g) ↔ ∀ p : ℕ, p.Prime → (p : ℝ) ≤ y → p ≠ Z → ¬ p ∣ g + a p)) := by
  classical
  obtain ⟨hy_pos, hlog_y_ge, hll_ge, _, hsLog_sq, hW_ge_half, hW_le_exp, hW_le_y4, hW_ge8, _⟩ :=
    goodY_W_bounds hG hM_pos hq0_prime
  have hlog_y_pos : 0 < Real.log y := (Real.exp_pos _).trans_le hlog_y_ge
  have hll_pos : 0 < Real.log (Real.log y) := (Real.exp_pos 1).trans_le hll_ge
  have hz_ge_y : y ≤ z := by linarith
  have hz_pos : 0 < z := by linarith
  have hlog_z_ge : Real.log y ≤ Real.log z := Real.log_le_log hy_pos hz_ge_y
  set sLog : ℝ := (Real.log y) ^ (1 / 2 : ℝ)
  have hsLog_pos : 0 < sLog := by positivity
  have hlog_ge_240 : 240 ≤ Real.log y := by nlinarith only [hG.hsLog240, hsLog_sq]
  set W : ℕ := Nat.floor (Real.exp sLog)
  set L_nat : ℕ := Nat.floor ((Real.log y) ^ 2)
  have hL_ge_2k : 2 * k + 2 < L_nat := by
    have h2 : (Real.log y) ^ 2 - 1 < (L_nat : ℝ) := Nat.sub_one_lt_floor _
    have hlog_sq_big : 10 ≤ (Real.log y) ^ 2 := by nlinarith only [hlog_ge_240]
    have hR : ((2 * k + 2 : ℕ) : ℝ) < (L_nat : ℝ) := by linarith [hG.h2k_log2]
    exact_mod_cast hR
  let P0 := P0Set y Z
  let S0 := S0Set y z h
  obtain ⟨ω, hω_ok, hS0_surv_le⟩ :=
    sieve_kindC_survivors hM_pos hq0_prime hG hz_ge_y hz_hi' hlog_z_le h hh_bounds
  let U : Finset ℕ := (Finset.Icc 1 (Nat.floor z)).filter (fun g =>
    (∀ i : Fin k, h i ≠ g) ∧ (∀ p : P0, ¬ p.1 ∣ g + ω p) ∧
    (∀ p : ℕ, p.Prime → W < p → (p : ℝ) ≤ y / 4 → p ≠ Z → ¬ p ∣ g))
  let S0_surv := S0.filter (fun g => ∀ p : P0, ¬ p.1 ∣ g + ω p)
  let Sm := smoothFinset (Nat.floor z) W
  let SmZ := Sm.image (fun m => Z * m)
  let MultZ2 := (Finset.Icc 1 (Nat.floor (z / (W : ℝ) ^ 2))).image (fun m => Z ^ 2 * m)
  have hU_cover : U ⊆ S0_surv ∪ (Sm ∪ (SmZ ∪ MultZ2)) := by
    intro g hg
    obtain ⟨hgIcc, hg_ne, hg_P0, hg_med⟩ := Finset.mem_filter.mp hg
    by_cases hbig : ∃ q : ℕ, q.Prime ∧ y / 4 < (q : ℝ) ∧ q ∣ g
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨?_, hg_P0⟩)
      dsimp only [S0, S0Set]
      exact Finset.mem_filter.mpr ⟨hgIcc, hg_ne, hbig⟩
    · push Not at hbig
      have hfac_le : ∀ p ∈ g.primeFactors, (p : ℝ) ≤ y / 4 := fun p hp => by
        by_contra hgt
        push Not at hgt
        exact hbig p (Nat.prime_of_mem_primeFactors hp) hgt (Nat.dvd_of_mem_primeFactors hp)
      by_cases hZ_case : W < Z ∧ Z ∣ g
      · obtain ⟨hWZ, hZg⟩ := hZ_case
        have hZ_ne1 : Z ≠ 1 := by omega
        have hZ_info : Z.Prime ∧ c * Real.log z ≤ (Z : ℝ) := hZ.resolve_left hZ_ne1
        by_cases hZ2 : Z ^ 2 ∣ g
        · refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ ?_))
          obtain ⟨m', hm'⟩ := hZ2
          refine Finset.mem_image.mpr ⟨m', Finset.mem_Icc.mpr ⟨?_, ?_⟩, hm'.symm⟩
          · have hg_pos : 0 < g := (Finset.mem_Icc.mp hgIcc).1
            by_contra h0; have hm0 : m' = 0 := by omega
            rw [hm0, mul_zero] at hm'; omega
          · refine Nat.le_floor ?_
            rw [le_div_iff₀ (by positivity : (0 : ℝ) < (W : ℝ) ^ 2)]
            have hW_ltZ : (W : ℝ) ^ 2 ≤ (Z : ℝ) ^ 2 := by gcongr
            have hg_le : (g : ℝ) ≤ z := (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hgIcc).2
            have hcast : (Z : ℝ) ^ 2 * (m' : ℝ) = (g : ℝ) := by exact_mod_cast hm'.symm
            nlinarith only [hW_ltZ, hg_le, hcast, Nat.cast_nonneg (α := ℝ) m']
        · refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ ?_))
          obtain ⟨m', hm'⟩ := hZg
          have hg_pos : 0 < g := (Finset.mem_Icc.mp hgIcc).1
          have hm'_pos : 0 < m' := by
            by_contra h0; have hm0 : m' = 0 := by omega
            rw [hm0, mul_zero] at hm'; omega
          have hm'_le_z : m' ≤ Nat.floor z := by
            have : m' ≤ g := by rw [hm']; exact Nat.le_mul_of_pos_left m' hZ_info.1.pos
            exact this.trans (Finset.mem_Icc.mp hgIcc).2
          have hm'_notZ : ¬ Z ∣ m' := fun hd => hZ2 (by
            obtain ⟨t', rfl⟩ := hd; exact ⟨t', by rw [hm']; ring⟩)
          have hm'_le_y4 : (m' : ℝ) ≤ y / 4 := by
            have hg_le : (g : ℝ) ≤ z := (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hgIcc).2
            have hcast : (Z : ℝ) * (m' : ℝ) = (g : ℝ) := by exact_mod_cast hm'.symm
            have hZ_lo : c * Real.log y ≤ (Z : ℝ) :=
              (mul_le_mul_of_nonneg_left hlog_z_ge hc.le).trans hZ_info.2
            have hcy : 0 < c * Real.log y := mul_pos hc hlog_y_pos
            have h1 : (c * Real.log y) * (m' : ℝ) ≤ z := by
              nlinarith only [hZ_lo, hcast, hg_le, Nat.cast_nonneg (α := ℝ) m']
            have h2 : z ≤ (c * Real.log y) * (y / 4) := by
              nlinarith only [hz_hi', hG.hll_c, hy_pos]
            nlinarith only [h1, h2, hcy]
          refine Finset.mem_image.mpr ⟨m', Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm'_pos, hm'_le_z⟩, ?_⟩, hm'.symm⟩
          intro p hp
          have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
          have hp_dvd_m : p ∣ m' := Nat.dvd_of_mem_primeFactors hp
          have hp_ne_Z : p ≠ Z := fun heq => hm'_notZ (heq ▸ hp_dvd_m)
          have hp_le_y4 : (p : ℝ) ≤ y / 4 :=
            (Nat.cast_le.mpr (Nat.le_of_dvd hm'_pos hp_dvd_m)).trans hm'_le_y4
          have hp_dvd_g : p ∣ g := by rw [hm']; exact dvd_mul_of_dvd_right hp_dvd_m Z
          by_contra hgtW
          exact hg_med p hp_prime (Nat.lt_of_not_ge hgtW) hp_le_y4 hp_ne_Z hp_dvd_g
      · refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
        refine Finset.mem_filter.mpr ⟨hgIcc, fun p hp => ?_⟩
        by_contra hgtW
        have hWp : W < p := Nat.lt_of_not_ge hgtW
        have hp_dvd_g : p ∣ g := Nat.dvd_of_mem_primeFactors hp
        have hp_ne_Z : p ≠ Z := fun heq => hZ_case ⟨heq ▸ hWp, heq ▸ hp_dvd_g⟩
        exact hg_med p (Nat.prime_of_mem_primeFactors hp) hWp (hfac_le p hp) hp_ne_Z hp_dvd_g
  have hSm_le : (Sm.card : ℝ) ≤ 0.01 * y / Real.log y := by
    have hflz_ge1 : 1 ≤ Nat.floor z := Nat.le_floor (by norm_num; linarith [hG.hy64])
    have hsm := smoothFinset_card_le hflz_ge1 hW_ge8
    have hflz_le_z : ((Nat.floor z : ℕ) : ℝ) ≤ z := Nat.floor_le (by linarith)
    have hflz_ge_y : y ≤ ((Nat.floor z : ℕ) : ℝ) := by
      have : z - 1 < (Nat.floor z : ℝ) := Nat.sub_one_lt_floor z
      linarith [hG.hy64]
    have hlog_flz : Real.log y ≤ Real.log ((Nat.floor z : ℕ) : ℝ) :=
      Real.log_le_log hy_pos hflz_ge_y
    have hlogW_le : Real.log (W : ℝ) ≤ sLog := by
      have := Real.log_le_log (by exact_mod_cast (show 0 < W by omega)) hW_le_exp
      rwa [Real.log_exp] at this
    have hlogW_pos : 0 < Real.log (W : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < W by omega))
    have hdiv_ge : sLog ≤ Real.log ((Nat.floor z : ℕ) : ℝ) / Real.log (W : ℝ) := by
      rw [le_div_iff₀ hlogW_pos]
      have hsq : sLog * sLog = Real.log y := by rw [← sq, hsLog_sq]
      calc sLog * Real.log (W : ℝ) ≤ sLog * sLog := mul_le_mul_of_nonneg_left hlogW_le hsLog_pos.le
        _ = Real.log y := hsq
        _ ≤ Real.log ((Nat.floor z : ℕ) : ℝ) := hlog_flz
    calc (Sm.card : ℝ)
        ≤ 1024 * Real.exp 198 * ((Nat.floor z : ℕ) : ℝ) * (Real.log (W : ℝ)) ^ 66 *
            Real.exp (-Real.log ((Nat.floor z : ℕ) : ℝ) / Real.log (W : ℝ)) := hsm
      _ ≤ 1024 * Real.exp 198 * (y * (Real.log (Real.log y) / 2)) * sLog ^ 66 *
            Real.exp (-sLog) := by
          have hz_half : ((Nat.floor z : ℕ) : ℝ) ≤ y * (Real.log (Real.log y) / 2) := by linarith
          have hexp_mono : Real.exp (-Real.log ((Nat.floor z : ℕ) : ℝ) / Real.log (W : ℝ)) ≤
              Real.exp (-sLog) := by
            rw [neg_div]; exact Real.exp_le_exp.mpr (neg_le_neg hdiv_ge)
          gcongr
      _ = (1024 * Real.exp 198 * (Real.log (Real.log y) / 2) * sLog ^ 66 * Real.exp (-sLog)) * y := by ring
      _ ≤ (1 / (100 * Real.log y)) * y := mul_le_mul_of_nonneg_right hG.hsm_bd hy_pos.le
      _ = 0.01 * y / Real.log y := by ring
  have hMultZ2_le : (MultZ2.card : ℝ) ≤ 0.01 * y / Real.log y := by
    have hcard1 : (MultZ2.card : ℝ) ≤ z / (W : ℝ) ^ 2 := by
      have himg : MultZ2.card ≤ (Finset.Icc 1 (Nat.floor (z / (W : ℝ) ^ 2))).card :=
        Finset.card_image_le
      calc (MultZ2.card : ℝ)
          ≤ ((Finset.Icc 1 (Nat.floor (z / (W : ℝ) ^ 2))).card : ℝ) := by exact_mod_cast himg
        _ = (Nat.floor (z / (W : ℝ) ^ 2) : ℝ) := by
            rw [Nat.card_Icc, Nat.add_sub_cancel]
        _ ≤ z / (W : ℝ) ^ 2 := Nat.floor_le (by positivity)
    have hW_ge_log2 : 20 * (Real.log y) ^ 2 ≤ (W : ℝ) ^ 2 := by
      have hL_sq : (Real.log y) ^ 2 ≤ (W : ℝ) := by
        have hexp5 : sLog ^ 5 / (Nat.factorial 5 : ℝ) ≤ Real.exp sLog :=
          Real.pow_div_factorial_le_exp sLog hsLog_pos.le 5
        have hs4 : sLog ^ 4 = (Real.log y) ^ 2 := by
          rw [show sLog ^ 4 = (sLog ^ 2) ^ 2 by ring, hsLog_sq]
        have hfact5 : (Nat.factorial 5 : ℝ) = 120 := by norm_num [Nat.factorial]
        rw [hfact5] at hexp5
        have h54 : sLog ^ 5 = sLog * sLog ^ 4 := by ring
        rw [h54] at hexp5
        have h2 : 2 * (Real.log y) ^ 2 ≤ Real.exp sLog := by
          nlinarith only [hexp5, hs4, hG.hsLog240, pow_nonneg hsLog_pos.le 4]
        linarith
      have hlog_ge20 : 20 ≤ (Real.log y) ^ 2 := by nlinarith only [hlog_ge_240]
      nlinarith only [hL_sq, hlog_ge20]
    have hW2_pos : (0 : ℝ) < (W : ℝ) ^ 2 := by positivity
    calc (MultZ2.card : ℝ) ≤ z / (W : ℝ) ^ 2 := hcard1
      _ ≤ (y * Real.log (Real.log y) / 2) / (20 * (Real.log y) ^ 2) :=
          div_le_div₀ (by positivity) (by linarith) (by positivity) hW_ge_log2
      _ ≤ (y * (Real.log y / 5)) / (20 * (Real.log y) ^ 2) := by
          gcongr
          have hll_le : Real.log (Real.log y) ≤ 2 * sLog := by
            have := Real.log_le_rpow_div (x := Real.log y) (ε := 1 / 2) hlog_y_pos.le (by norm_num)
            have hdiv : sLog / (1 / 2 : ℝ) = 2 * sLog := by ring
            linarith
          have hlog_cmp : Real.log (Real.log y) / 2 ≤ Real.log y / 5 := by
            nlinarith only [hll_le, hG.hsLog240, hsLog_sq]
          nlinarith only [hlog_cmp, hy_pos]
      _ = 0.01 * y / Real.log y := by field_simp; ring
  have hU_card : (U.card : ℝ) ≤ 0.04 * y / Real.log y := by
    have h1 := Finset.card_le_card hU_cover
    have h2 := Finset.card_union_le S0_surv (Sm ∪ (SmZ ∪ MultZ2))
    have h3 := Finset.card_union_le Sm (SmZ ∪ MultZ2)
    have h4 := Finset.card_union_le SmZ MultZ2
    have h5 : SmZ.card ≤ Sm.card := Finset.card_image_le
    have hnat : U.card ≤ S0_surv.card + Sm.card + Sm.card + MultZ2.card := by omega
    have hR : (U.card : ℝ) ≤ (S0_surv.card : ℝ) + (Sm.card : ℝ) + (Sm.card : ℝ) + (MultZ2.card : ℝ) := by
      exact_mod_cast hnat
    have hS0_surv_le' : (S0_surv.card : ℝ) ≤ 0.01 * y / Real.log y := hS0_surv_le
    have h4eq : 0.04 * y / Real.log y = 4 * (0.01 * y / Real.log y) := by ring
    linarith
  let P3 : Finset ℕ := (Nat.floor y).primesLE.filter (fun p : ℕ => y / 4 < (p : ℝ) ∧ p ≠ Z)
  let forb : ℕ → Finset ℕ := fun g =>
    P3.filter (fun p => ∃ i : Fin k, p ∣ Int.natAbs ((g : ℤ) - (h i : ℤ)))
  have hforb_le : ∀ g ∈ U, (forb g).card ≤ k := fun g hg => by
    have hg_Icc := (Finset.mem_filter.mp hg).1
    have hg_ne := (Finset.mem_filter.mp hg).2.1
    have hsub : forb g ⊆ Finset.univ.biUnion
        (fun i : Fin k => P3.filter (fun p => p ∣ Int.natAbs ((g : ℤ) - (h i : ℤ)))) := by
      intro p hp
      obtain ⟨hpP3, i, hi⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hpP3, hi⟩⟩
    have hcard_each : ∀ i : Fin k,
        (P3.filter (fun p => p ∣ Int.natAbs ((g : ℤ) - (h i : ℤ)))).card ≤ 1 := fun i => by
      refine Finset.card_le_one.mpr fun p1 hp1 p2 hp2 => ?_
      by_contra hne
      obtain ⟨hp1P3, hp1d⟩ := Finset.mem_filter.mp hp1
      obtain ⟨hp2P3, hp2d⟩ := Finset.mem_filter.mp hp2
      have hp1_pr : p1.Prime := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp1P3).1
      have hp2_pr : p2.Prime := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp2P3).1
      have hcop : Nat.Coprime p1 p2 := (Nat.coprime_primes hp1_pr hp2_pr).mpr hne
      have hmul_dvd : p1 * p2 ∣ Int.natAbs ((g : ℤ) - (h i : ℤ)) :=
        hcop.mul_dvd_of_dvd_of_dvd hp1d hp2d
      have hpos : 0 < Int.natAbs ((g : ℤ) - (h i : ℤ)) := Int.natAbs_pos.mpr (fun h0 =>
        hg_ne i (by exact_mod_cast (sub_eq_zero.mp h0).symm))
      have hle_nat : p1 * p2 ≤ Int.natAbs ((g : ℤ) - (h i : ℤ)) := Nat.le_of_dvd hpos hmul_dvd
      have hp1_gt : y / 4 < (p1 : ℝ) := (Finset.mem_filter.mp hp1P3).2.1
      have hp2_gt : y / 4 < (p2 : ℝ) := (Finset.mem_filter.mp hp2P3).2.1
      have habs_le : (Int.natAbs ((g : ℤ) - (h i : ℤ)) : ℝ) ≤ z := by
        have hg_le : (g : ℝ) ≤ z := (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hg_Icc).2
        have hh_le : (h i : ℝ) ≤ z := (hh_bounds i).2
        have hle_max : Int.natAbs ((g : ℤ) - (h i : ℤ)) ≤ max g (h i) := by omega
        calc (Int.natAbs ((g : ℤ) - (h i : ℤ)) : ℝ)
            ≤ ((max g (h i) : ℕ) : ℝ) := by exact_mod_cast hle_max
          _ = max (g : ℝ) (h i : ℝ) := Nat.cast_max g (h i)
          _ ≤ z := max_le hg_le hh_le
      have hprod_gt : (y / 4) * (y / 4) < (p1 : ℝ) * (p2 : ℝ) :=
        mul_lt_mul'' hp1_gt hp2_gt (by positivity) (by positivity)
      have hle_R : (p1 : ℝ) * (p2 : ℝ) ≤ z :=
        (show (p1 : ℝ) * (p2 : ℝ) ≤ (Int.natAbs ((g : ℤ) - (h i : ℤ)) : ℝ) by exact_mod_cast hle_nat).trans habs_le
      nlinarith only [hprod_gt, hle_R, hz_hi', hG.hll_y16, hy_pos]
    calc (forb g).card
        ≤ (Finset.univ.biUnion
            (fun i : Fin k => P3.filter (fun p => p ∣ Int.natAbs ((g : ℤ) - (h i : ℤ))))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ i : Fin k, (P3.filter (fun p => p ∣ Int.natAbs ((g : ℤ) - (h i : ℤ)))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum fun i _ => hcard_each i
      _ = k := by simp
  have hcap : ∀ g ∈ U, U.card + (forb g).card ≤ P3.card := fun g hg => by
    have hP3 := hG.hP3_card Z
    have hf := hforb_le g hg
    have hR : (U.card : ℝ) + ((forb g).card : ℝ) ≤ (P3.card : ℝ) := by
      have hfR : ((forb g).card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hf
      have hkR := hG.hk_res
      have hpos : (0 : ℝ) < y / Real.log y := div_pos hy_pos hlog_y_pos
      have h09 : 0.04 * y / Real.log y + 0.05 * y / Real.log y ≤ 0.15 * y / Real.log y := by
        have h1 : 0.04 * y / Real.log y + 0.05 * y / Real.log y = 0.09 * (y / Real.log y) := by ring
        have h2 : 0.15 * y / Real.log y = 0.15 * (y / Real.log y) := by ring
        nlinarith only [hpos, h1, h2]
      linarith
    exact_mod_cast hR
  obtain ⟨f, hf_inj, hf_prop⟩ := greedy_injective_match U P3 forb hcap
  let safeRes : ℕ → ℕ := fun p =>
    if hk_lt : k < p then Classical.choose (exists_avoiding_residue hk_lt h) else 0
  have hsafe : ∀ p : ℕ, k < p → ∀ i : Fin k, ¬ p ∣ h i + safeRes p := fun p hkp i => by
    simp only [safeRes, dif_pos hkp]
    exact (Classical.choose_spec (exists_avoiding_residue hkp h)).2 i
  let a : ℕ → ℕ := fun p =>
    if hp0 : p ∈ P0 then ω ⟨p, hp0⟩
    else if hp3 : p ∈ P3 then
      if hex : ∃ g ∈ U, f g = p then
        let g := Classical.choose hex
        (p - g % p) % p
      else safeRes p
    else if p ≤ k then 0
    else if p ≤ L_nat then safeRes p
    else 0
  refine ⟨a, ?_, ?_⟩
  · intro p hp_prime
    by_cases hpk : p ≤ k
    · refine ⟨0, fun i hdvd => ?_⟩
      rw [add_zero] at hdvd
      have hp_dvd_Pk : p ∣ Pk := by rw [hPk_eq]; exact dvd_mul_of_dvd_right (Nat.dvd_factorial hp_prime.pos hpk) _
      have hmod : h i % p = 1 % p := by
        have h1 := hh_mod_Pk i
        have := Nat.mod_mod_of_dvd (h i) hp_dvd_Pk
        rw [h1] at this; exact this.symm
      rw [Nat.mod_eq_of_lt hp_prime.one_lt] at hmod
      have h0 := Nat.mod_eq_zero_of_dvd hdvd
      omega
    · exact ⟨safeRes p, hsafe p (Nat.lt_of_not_ge hpk)⟩
  · intro g hg_pos hg_le
    constructor
    · rintro ⟨i, rfl⟩ p hp_prime hp_ley hp_neZ
      by_cases hp0 : p ∈ P0
      · simp only [a, dif_pos hp0]
        exact (hω_ok ⟨p, hp0⟩).2 i
      · by_cases hp3 : p ∈ P3
        · simp only [a, dif_neg hp0, dif_pos hp3]
          by_cases hex : ∃ g' ∈ U, f g' = p
          · simp only [dif_pos hex]
            set g' := Classical.choose hex
            have hg'_spec : g' ∈ U ∧ f g' = p := Classical.choose_spec hex
            have hnot_forb : p ∉ forb g' := hg'_spec.2 ▸ (hf_prop g' hg'_spec.1).2
            intro hdvd
            have hmod : h i % p = g' % p := (dvd_add_iff_mod_eq hp_prime.pos).mp hdvd
            have hzdvd : (p : ℤ) ∣ (g' : ℤ) - (h i : ℤ) := by
              rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod]
              have h1 : (g' : ℤ) % (p : ℤ) = (h i : ℤ) % (p : ℤ) := by exact_mod_cast hmod.symm
              rw [h1, sub_self, Int.zero_emod]
            exact hnot_forb (Finset.mem_filter.mpr ⟨hp3, i, Int.natCast_dvd.mp hzdvd⟩)
          · simp only [dif_neg hex]
            have hkp : k < p := by
              have hgt : y / 4 < (p : ℝ) := (Finset.mem_filter.mp hp3).2.1
              have hR : (k : ℝ) < (p : ℝ) := by
                have hyk : ((4 * k + 4 : ℕ) : ℝ) ≤ y := hG.hy_k
                push_cast at hyk; linarith
              exact_mod_cast hR
            exact hsafe p hkp i
        · simp only [a, dif_neg hp0, dif_neg hp3]
          by_cases hpk : p ≤ k
          · simp only [if_pos hpk, add_zero]
            intro hdvd
            have hp_dvd_Pk : p ∣ Pk := by rw [hPk_eq]; exact dvd_mul_of_dvd_right (Nat.dvd_factorial hp_prime.pos hpk) _
            have hmod : h i % p = 1 % p := by
              have h1 := hh_mod_Pk i
              have := Nat.mod_mod_of_dvd (h i) hp_dvd_Pk
              rw [h1] at this; exact this.symm
            rw [Nat.mod_eq_of_lt hp_prime.one_lt] at hmod
            have h0 := Nat.mod_eq_zero_of_dvd hdvd
            omega
          · simp only [if_neg hpk]
            by_cases hpL : p ≤ L_nat
            · simp only [if_pos hpL]
              exact hsafe p (Nat.lt_of_not_ge hpk) i
            · simp only [if_neg hpL, add_zero]
              have hWp : W < p := by
                by_contra hleW
                push Not at hleW
                exact hp0 (Finset.mem_filter.mpr
                  ⟨Nat.mem_primesLE.mpr ⟨hleW, hp_prime⟩, Nat.lt_of_not_ge hpL, hp_neZ⟩)
              intro hdvd
              have hmem : p ∈ (h i).primeFactors :=
                Nat.mem_primeFactors.mpr ⟨hp_prime, hdvd, (hh_bounds i).1.ne'⟩
              have hleW : p ≤ W := hh_smooth i p hmem
              omega
    · intro hsurv
      by_contra hne
      push Not at hne
      have hg_U : g ∈ U := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hg_pos, Nat.le_floor hg_le⟩, hne, ?_, ?_⟩
        · intro p
          have hp_pr : p.1.Prime := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp p.2).1
          have hp_leW : p.1 ≤ W := (Nat.mem_primesLE.mp (Finset.mem_filter.mp p.2).1).1
          have hp_ley : (p.1 : ℝ) ≤ y := (Nat.cast_le.mpr hp_leW).trans (by linarith)
          have hp_neZ : p.1 ≠ Z := (Finset.mem_filter.mp p.2).2.2
          have hs := hsurv p.1 hp_pr hp_ley hp_neZ
          simpa [a, dif_pos p.2] using hs
        · intro p hp_prime hWp hp_y4 hp_neZ
          have hp_ley : (p : ℝ) ≤ y := by linarith
          have hp0 : p ∉ P0 := fun hm => by
            have hleW : p ≤ W := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hm).1).1
            omega
          have hp3 : p ∉ P3 := fun hm => by
            have := (Finset.mem_filter.mp hm).2.1; linarith
          have hL_le_W' : L_nat ≤ W := by
            have hexp5 : sLog ^ 5 / (Nat.factorial 5 : ℝ) ≤ Real.exp sLog :=
              Real.pow_div_factorial_le_exp sLog hsLog_pos.le 5
            have hs4 : sLog ^ 4 = (Real.log y) ^ 2 := by
              rw [show sLog ^ 4 = (sLog ^ 2) ^ 2 by ring, hsLog_sq]
            have hfact5 : (Nat.factorial 5 : ℝ) = 120 := by norm_num [Nat.factorial]
            rw [hfact5] at hexp5
            have h54 : sLog ^ 5 = sLog * sLog ^ 4 := by ring
            rw [h54] at hexp5
            have h1 : (Real.log y) ^ 2 ≤ Real.exp sLog / 2 := by
              nlinarith only [hexp5, hs4, hG.hsLog240, pow_nonneg hsLog_pos.le 4]
            have hL_le_R : (L_nat : ℝ) ≤ (W : ℝ) := (Nat.floor_le (by positivity)).trans (by linarith)
            exact_mod_cast hL_le_R
          have hnot_k : ¬ p ≤ k := by omega
          have hnot_L : ¬ p ≤ L_nat := by omega
          have hs := hsurv p hp_prime hp_ley hp_neZ
          have hap : a p = 0 := by
            dsimp only [a]
            rw [dif_neg hp0, dif_neg hp3, if_neg hnot_k, if_neg hnot_L]
          rwa [hap, add_zero] at hs
      let p := f g
      have hpP3 : p ∈ P3 := (hf_prop g hg_U).1
      have hp_pr : p.Prime := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hpP3).1
      have hp_ley : (p : ℝ) ≤ y :=
        (Nat.cast_le.mpr (Nat.mem_primesLE.mp (Finset.mem_filter.mp hpP3).1).1).trans
          (Nat.floor_le hy_pos.le)
      have hp_neZ : p ≠ Z := (Finset.mem_filter.mp hpP3).2.2
      have hp0 : p ∉ P0 := fun hm => by
        have h1 : (p : ℝ) ≤ (W : ℝ) := by
          exact_mod_cast (Nat.mem_primesLE.mp (Finset.mem_filter.mp hm).1).1
        have h2 : y / 4 < (p : ℝ) := (Finset.mem_filter.mp hpP3).2.1
        linarith
      have hex : ∃ g' ∈ U, f g' = p := ⟨g, hg_U, rfl⟩
      have huniq : Classical.choose hex = g := by
        have hspec := Classical.choose_spec hex
        exact hf_inj hspec.1 hg_U hspec.2
      have hap : a p = (p - g % p) % p := by
        simp only [a, dif_neg hp0, dif_pos hpP3, dif_pos hex, huniq]
      exact hsurv p hp_pr hp_ley hp_neZ (hap ▸ dvd_add_mod_complement hp_pr.pos)

private lemma main_theorem_strict :
    ∀ c : ℝ, 0 < c → ∀ k : ℕ, 1 ≤ k → ∀ β : Fin k → ℝ, Monotone β → (∀ i, 0 ≤ β i) →
      ∀ x : ℝ, 1 ≤ x → ∃ y₀ C : ℝ, ∀ (y z : ℝ) (Z : ℕ), y₀ ≤ y →
        (∀ i, 2 * y * (1 + (1 + β i) * x) ≤ 2 * z) →
        2 * z ≤ y * Real.log (Real.log y) / Real.log (Real.log (Real.log y)) →
        (Z = 1 ∨ (Z.Prime ∧ c * Real.log z ≤ (Z : ℝ))) →
        ∃ (a : ℕ → ℕ) (h : Fin k → ℕ), StrictMono h ∧
          (∀ p : ℕ, p.Prime → ∃ r : ℕ, ∀ i, ¬ p ∣ h i + r) ∧
          (∀ g : ℕ, 0 < g → (g : ℝ) ≤ z →
            ((∃ i, h i = g) ↔ ∀ p : ℕ, p.Prime → (p : ℝ) ≤ y → p ≠ Z → ¬ p ∣ g + a p)) ∧
          (∀ i, 0 < h i ∧ (h i : ℝ) ≤ z) ∧
          (∀ i j, i < j → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (h j : ℤ) - (h i : ℤ) → (p : ℝ) ≤ y) ∧
          ∀ i, |(h i : ℝ) - (β i * x * y + y)| ≤ C * y * Real.exp (-(Real.log y) ^ ((1 : ℝ) / 4)) := by
  intro c hc k hk β hβ_mono hβ_nn x hx
  let iLast : Fin k := ⟨k - 1, by omega⟩
  let M : ℕ := Nat.ceil ((1 + β iLast) * x) + 3
  have hM_pos : 1 ≤ M := by dsimp [M]; omega
  let s : ℕ := Nat.clog 2 M + 1
  have hM_le_2s : M ≤ 2 ^ s := by
    have := Nat.le_pow_clog (by norm_num : 1 < 2) M
    have hpow : 2 ^ Nat.clog 2 M ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by dsimp [s]; omega)
    exact this.trans hpow
  let Pk : ℕ := 2 ^ s * k.factorial
  have hPk_gt1 : 1 < Pk := by
    have h1 : 1 ≤ k.factorial := Nat.factorial_pos k
    have h2 : 2 ≤ 2 ^ s := le_trans (by norm_num : 2 ≤ 2 ^ 1)
      (Nat.pow_le_pow_right (by norm_num) (show 1 ≤ s by dsimp [s]; omega))
    dsimp [Pk]; nlinarith only [h1, h2]
  let q0 : ℕ := (Pk + 1).minFac
  have hq0_prime : q0.Prime := Nat.minFac_prime (by omega)
  have hq0_cop : Nat.Coprime q0 Pk := by
    rw [Nat.Prime.coprime_iff_not_dvd hq0_prime]
    intro hdvd
    have hdvd1 : q0 ∣ Pk + 1 := Nat.minFac_dvd (Pk + 1)
    have h1 : q0 ∣ 1 := (Nat.dvd_add_right hdvd).mp hdvd1
    exact hq0_prime.not_dvd_one h1
  let C : ℝ := 16 * ((k + 1 : ℕ) : ℝ) * (Pk : ℝ) * (M : ℝ) * (q0 : ℝ)
  obtain ⟨y0, hy0⟩ := Filter.eventually_atTop.mp (eventually_goodY hc k M Pk q0)
  refine ⟨y0, C, fun y z Z hy hz_lo hz_hi hZ => ?_⟩
  have hG : GoodY c k M Pk q0 y := hy0 y hy
  obtain ⟨hy_pos, hlog_y_ge, hll_ge, hlll_ge, _, _, _, _, _, _⟩ :=
    goodY_W_bounds hG hM_pos hq0_prime
  have hll_pos : 0 < Real.log (Real.log y) := (Real.exp_pos 1).trans_le hll_ge
  have hz_hi' : 2 * z ≤ y * Real.log (Real.log y) :=
    hz_hi.trans (div_le_self (by positivity) hlll_ge)
  have hz_ge_2y : 2 * y ≤ z := by
    have h0 := hz_lo ⟨0, by omega⟩
    have hβ0 : 0 ≤ β ⟨0, by omega⟩ := hβ_nn ⟨0, by omega⟩
    have hprod : 1 ≤ (1 + β ⟨0, by omega⟩) * x := by nlinarith only [hβ0, hx]
    nlinarith only [h0, hprod, hy_pos]
  have hlog_z_le : Real.log z ≤ 2 * Real.log y := by
    have hz_le_y2 : z ≤ y ^ 2 := by
      have : y * Real.log (Real.log y) ≤ y * y :=
        mul_le_mul_of_nonneg_left (by linarith [hG.hll_y16, hG.hy64]) hy_pos.le
      nlinarith only [hz_hi', this]
    have := Real.log_le_log (by linarith) hz_le_y2
    rw [Real.log_pow] at this
    norm_num at this
    exact this
  obtain ⟨h, hh_strict, hh_mod_Pk, hh_bounds, hh_smooth, hh_diff_smooth, hh_approx⟩ :=
    build_protected_tuple hk hβ_mono hβ_nn hx rfl hM_le_2s rfl hPk_gt1 hq0_prime hq0_cop hG hz_lo
  obtain ⟨a, ha_adm, ha_cov⟩ :=
    build_covering hc hM_pos rfl hq0_prime hG hz_ge_2y hz_hi' hlog_z_le hZ h
      hh_mod_Pk hh_bounds hh_smooth
  exact ⟨a, h, hh_strict, ha_adm, ha_cov, hh_bounds, hh_diff_smooth, hh_approx⟩

end OMA.Erdos5BFMH2

theorem OMA.solution :
    OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R2.H2 := by
  classical
  intro K hK ε c hε hε1 hc β hβ_nn hβ_strict η hη
  have hK_pos : 0 < K := hK
  let e : Fin 9 × Fin K → Fin (9 * K) := fun a =>
    ⟨a.1.1 * K + a.2.1, by
      have h1 : a.1.1 < 9 := a.1.2
      have h2 : a.2.1 < K := a.2.2
      nlinarith⟩
  let eInv : Fin (9 * K) → Fin 9 × Fin K := fun idx =>
    (⟨idx.1 / K, Nat.div_lt_of_lt_mul (by have := idx.2; linarith)⟩,
     ⟨idx.1 % K, Nat.mod_lt idx.1 hK_pos⟩)
  have he_left : ∀ a : Fin 9 × Fin K, eInv (e a) = a := by
    intro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    apply Prod.ext <;> apply Fin.ext
    · change (i * K + j) / K = i
      rw [mul_comm, Nat.mul_add_div hK_pos, Nat.div_eq_of_lt hj, add_zero]
    · change (i * K + j) % K = j
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  have he_right : ∀ idx : Fin (9 * K), e (eInv idx) = idx := by
    intro ⟨m, hm⟩
    apply Fin.ext
    change m / K * K + m % K = m
    rw [mul_comm, Nat.div_add_mod]
  have he_inj : Function.Injective e := fun a b hab => by
    have := congrArg eInv hab
    rwa [he_left, he_left] at this
  have he_mono : ∀ a b : Fin 9 × Fin K, a.1 < b.1 → e a < e b := by
    intro a b hab
    change a.1.1 * K + a.2.1 < b.1.1 * K + b.2.1
    have h1 : a.1.1 + 1 ≤ b.1.1 := hab
    have h2 : a.2.1 < K := a.2.2
    nlinarith
  let β' : Fin (9 * K) → ℝ := fun idx => β (eInv idx).1
  have hβ'_mono : Monotone β' := by
    intro idx₁ idx₂ hle
    refine hβ_strict.monotone ?_
    change idx₁.1 / K ≤ idx₂.1 / K
    exact Nat.div_le_div_right hle
  have hβ'_nn : ∀ idx : Fin (9 * K), 0 ≤ β' idx := fun idx => hβ_nn (eInv idx).1
  have hx1 : (1 : ℝ) ≤ 1 / ε := (one_le_div hε).mpr hε1
  obtain ⟨y0, C, hmain⟩ :=
    OMA.Erdos5BFMH2.main_theorem_strict (c / 2) (by positivity) (9 * K) (by omega) β'
      hβ'_mono hβ'_nn (1 / ε) hx1
  let i8 : Fin 9 := ⟨8, by omega⟩
  let B0 : ℝ := 1 + (1 + β i8) * (1 / ε)
  have hB0_pos : 0 < B0 := by
    have hβ8 : 0 ≤ β i8 := hβ_nn i8
    dsimp [B0]; positivity
  have hβ'_le : ∀ idx : Fin (9 * K), 1 + (1 + β' idx) * (1 / ε) ≤ B0 := fun idx => by
    have hle8 : (eInv idx).1 ≤ i8 := by
      change (eInv idx).1.1 ≤ 8
      have := (eInv idx).1.2; omega
    have hβle : β (eInv idx).1 ≤ β i8 := hβ_strict.monotone hle8
    dsimp [B0, β']
    have hε0 : 0 ≤ 1 / ε := by positivity
    nlinarith only [hβle, hε0]
  have ht_logN : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht_y : Filter.Tendsto (fun N : ℕ => ε * Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hε ht_logN
  have ht_llN : Filter.Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp ht_logN
  have ht_lly : Filter.Tendsto (fun N : ℕ => Real.log (Real.log (ε * Real.log (N : ℝ))))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp ht_y)
  have ht_log_div : Filter.Tendsto (fun t : ℝ => Real.log t / t) Filter.atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have ht_u_div_logu : Filter.Tendsto (fun u : ℝ => u / Real.log u) Filter.atTop Filter.atTop := by
    have hpos : ∀ᶠ u : ℝ in Filter.atTop, 0 < Real.log u / u := by
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with u hu
      exact div_pos (Real.log_pos hu) (by linarith)
    have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_log_div hpos)
    exact hinv.congr fun u => inv_div _ _
  have ht_ratio : Filter.Tendsto (fun N : ℕ =>
      Real.log (Real.log (ε * Real.log (N : ℝ))) /
        Real.log (Real.log (Real.log (ε * Real.log (N : ℝ)))))
      Filter.atTop Filter.atTop :=
    ht_u_div_logu.comp ht_lly
  have ht_expq : Filter.Tendsto (fun N : ℕ =>
      Real.exp (-(Real.log (ε * Real.log (N : ℝ))) ^ ((1 : ℝ) / 4)))
      Filter.atTop (nhds 0) := by
    have hq : Filter.Tendsto (fun y : ℝ => (Real.log y) ^ ((1 : ℝ) / 4))
        Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp Real.tendsto_log_atTop
    have he : Filter.Tendsto (fun y : ℝ => Real.exp ((Real.log y) ^ ((1 : ℝ) / 4)))
        Filter.atTop Filter.atTop :=
      Real.tendsto_exp_atTop.comp hq
    have hinv : Filter.Tendsto (fun y : ℝ => (Real.exp ((Real.log y) ^ ((1 : ℝ) / 4)))⁻¹)
        Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp he
    exact (hinv.congr fun y => (Real.exp_neg _).symm).comp ht_y
  have hev_err : ∀ᶠ N : ℕ in Filter.atTop,
      (max C 1) * ε * Real.exp (-(Real.log (ε * Real.log (N : ℝ))) ^ ((1 : ℝ) / 4)) ≤ η := by
    have hlt := (ht_expq.const_mul ((max C 1) * ε)).eventually
      (eventually_lt_nhds (by simpa using hη : (max C 1) * ε * 0 < η))
    filter_upwards [hlt] with N hN using hN.le
  have hev_zN : ∀ᶠ N : ℕ in Filter.atTop,
      ε * Real.log (N : ℝ) * B0 + 2 ≤ (N : ℝ) := by
    have ht_div : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) / (N : ℝ))
        Filter.atTop (nhds 0) :=
      ht_log_div.comp tendsto_natCast_atTop_atTop
    have hpos_den : 0 < 2 * (ε * B0 + 1) := by positivity
    have hlt := ht_div.eventually (eventually_lt_nhds (div_pos one_pos hpos_den))
    filter_upwards [hlt, Filter.eventually_ge_atTop (4 : ℕ)] with N hN hN4
    have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hNR_ge4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
    have h1 : Real.log (N : ℝ) ≤ (N : ℝ) / (2 * (ε * B0 + 1)) := by
      have := (div_lt_iff₀ hNR_pos).mp hN
      have hmul : 1 / (2 * (ε * B0 + 1)) * (N : ℝ) = (N : ℝ) / (2 * (ε * B0 + 1)) := by ring
      linarith
    have h2 : ε * B0 * Real.log (N : ℝ) ≤ (N : ℝ) / 2 := by
      have h3 : ε * B0 * ((N : ℝ) / (2 * (ε * B0 + 1))) ≤ (N : ℝ) / 2 := by
        rw [show ε * B0 * ((N : ℝ) / (2 * (ε * B0 + 1))) =
            (ε * B0 / (ε * B0 + 1)) * ((N : ℝ) / 2) by field_simp]
        have hfrac : ε * B0 / (ε * B0 + 1) ≤ 1 :=
          (div_le_one (by positivity)).mpr (by linarith)
        nlinarith
      have h4 : ε * B0 * Real.log (N : ℝ) ≤ ε * B0 * ((N : ℝ) / (2 * (ε * B0 + 1))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith
    linarith
  filter_upwards [ht_y.eventually (Filter.eventually_ge_atTop (max y0 1)),
    ht_logN.eventually (Filter.eventually_ge_atTop (2 : ℝ)),
    ht_llN.eventually (Filter.eventually_ge_atTop (max (Real.log (ε * B0 + 1)) 1)),
    ht_ratio.eventually (Filter.eventually_ge_atTop (2 * B0 + 4)),
    hev_err, hev_zN] with N hy_ge hlogN2 hllN hrat herr hzN Z hZ
  set y : ℝ := ε * Real.log (N : ℝ)
  set z_real : ℝ := y * B0 + 2
  have hy_y0 : y0 ≤ y := (le_max_left y0 1).trans hy_ge
  have hy_ge1 : 1 ≤ y := (le_max_right y0 1).trans hy_ge
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hz_lo : ∀ idx : Fin (9 * K), 2 * y * (1 + (1 + β' idx) * (1 / ε)) ≤ 2 * z_real := fun idx => by
    have hle := hβ'_le idx
    dsimp [z_real]
    nlinarith
  have hz_hi : 2 * z_real ≤ y * Real.log (Real.log y) / Real.log (Real.log (Real.log y)) := by
    have h1 : 2 * z_real ≤ y * (2 * B0 + 4) := by dsimp [z_real]; nlinarith
    have h2 : y * (2 * B0 + 4) ≤ y * (Real.log (Real.log y) / Real.log (Real.log (Real.log y))) :=
      mul_le_mul_of_nonneg_left hrat (by linarith)
    rw [← mul_div_assoc] at h2
    linarith
  have hZ' : Z = 1 ∨ (Z.Prime ∧ (c / 2) * Real.log z_real ≤ (Z : ℝ)) := by
    rcases hZ with rfl | ⟨hZp, hZlo⟩
    · exact Or.inl rfl
    · right
      refine ⟨hZp, ?_⟩
      have hz_le_prod : z_real ≤ (ε * B0 + 1) * Real.log (N : ℝ) := by
        dsimp [z_real, y]; nlinarith
      have hz_pos : 0 < z_real := by dsimp [z_real]; positivity
      have hlog_z : Real.log z_real ≤ 2 * Real.log (Real.log (N : ℝ)) := by
        have h1 := Real.log_le_log hz_pos hz_le_prod
        rw [Real.log_mul (by positivity) hlogN_pos.ne'] at h1
        have hll1 : Real.log (ε * B0 + 1) ≤ Real.log (Real.log (N : ℝ)) :=
          (le_max_left _ _).trans hllN
        linarith
      nlinarith
  obtain ⟨a_fn, h', hh'_strict, ha_adm, ha_cov, hh'_bounds, hh'_diff, hh'_approx⟩ :=
    hmain y z_real Z hy_y0 hz_lo hz_hi hZ'
  let z : ℕ := Nat.floor z_real
  let h : Fin 9 × Fin K → ℕ := fun a => h' (e a)
  refine ⟨z, h, a_fn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.floor_le_of_le hzN
  · exact hh'_strict.injective.comp he_inj
  · intro a
    obtain ⟨hpos, hle⟩ := hh'_bounds (e a)
    exact ⟨hpos, Nat.le_floor hle⟩
  · intro a b hab
    exact hh'_strict (he_mono a b hab)
  · intro p hp_prime
    obtain ⟨r0, hr0⟩ := ha_adm p hp_prime
    refine ⟨(p - r0 % p) % p, fun a hmod => ?_⟩
    have hdvd : p ∣ h' (e a) + r0 := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
      have h1 : h' (e a) % p = ((p - r0 % p) % p) % p := hmod
      rw [h1, Nat.mod_mod]
      have hlt : r0 % p < p := Nat.mod_lt r0 hp_prime.pos
      by_cases h0 : r0 % p = 0
      · rw [h0, Nat.sub_zero, Nat.mod_self, zero_add, Nat.zero_mod]
      · have hsub : p - r0 % p < p := by omega
        rw [Nat.mod_eq_of_lt hsub, Nat.sub_add_cancel hlt.le, Nat.mod_self]
    exact hr0 (e a) hdvd
  · intro a b hlt p hp_prime hdvd
    have he_lt : e a < e b := hh'_strict.lt_iff_lt.mp hlt
    have hdvdZ : (p : ℤ) ∣ (h' (e b) : ℤ) - (h' (e a) : ℤ) := by
      have hcast : ((h' (e b) - h' (e a) : ℕ) : ℤ) = (h' (e b) : ℤ) - (h' (e a) : ℤ) :=
        Nat.cast_sub hlt.le
      rw [← hcast]
      exact Int.natCast_dvd_natCast.mpr hdvd
    exact hh'_diff (e a) (e b) he_lt p hp_prime hdvdZ
  · intro a p ⟨hp_pr, hp_neZ, hp_ley⟩ hdvd
    have hsurv := (ha_cov (h a) (hh'_bounds (e a)).1 (hh'_bounds (e a)).2).mp ⟨e a, rfl⟩
    exact hsurv p hp_pr hp_ley hp_neZ (by rwa [add_comm] at hdvd)
  · intro u hu_pos hu_lez hu_ne
    by_contra hno
    push Not at hno
    have hu_leR : (u : ℝ) ≤ z_real := (Nat.cast_le.mpr hu_lez).trans (Nat.floor_le (by dsimp [z_real]; positivity))
    have hsurv : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ y → p ≠ Z → ¬ p ∣ u + a_fn p := fun p hp_pr hp_ley hp_neZ hdvd =>
      hno p ⟨hp_pr, hp_neZ, hp_ley⟩ (by rwa [add_comm])
    obtain ⟨idx, hidx⟩ := (ha_cov u hu_pos hu_leR).mpr hsurv
    exact hu_ne (eInv idx) (by dsimp [h]; rw [he_right, hidx])
  · intro a
    have happ := hh'_approx (e a)
    have hβeq : β' (e a) * (1 / ε) * y + y = (β a.1 + ε) * Real.log (N : ℝ) := by
      dsimp [β', y]
      rw [he_left]
      field_simp [hε.ne']
    rw [hβeq] at happ
    have hdiv : (h a : ℝ) / Real.log (N : ℝ) - (β a.1 + ε) =
        ((h a : ℝ) - (β a.1 + ε) * Real.log (N : ℝ)) / Real.log (N : ℝ) := by
      field_simp [hlogN_pos.ne']
    rw [hdiv, abs_div, abs_of_pos hlogN_pos, div_le_iff₀ hlogN_pos]
    have hC_le : C ≤ max C 1 := le_max_left C 1
    calc |(h a : ℝ) - (β a.1 + ε) * Real.log (N : ℝ)|
        ≤ C * y * Real.exp (-(Real.log y) ^ ((1 : ℝ) / 4)) := happ
      _ ≤ (max C 1) * y * Real.exp (-(Real.log y) ^ ((1 : ℝ) / 4)) := by gcongr
      _ = ((max C 1) * ε * Real.exp (-(Real.log y) ^ ((1 : ℝ) / 4))) * Real.log (N : ℝ) := by
          dsimp [y]; ring
      _ ≤ η * Real.log (N : ℝ) := mul_le_mul_of_nonneg_right herr hlogN_pos.le
