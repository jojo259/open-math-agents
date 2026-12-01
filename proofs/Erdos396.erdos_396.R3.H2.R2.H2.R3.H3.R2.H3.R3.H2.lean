import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R2_H3_R3

/-!
# Proof of `Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R2.H3.R3.H2`

Shows that if `p ^ L ∣ n + 1` for prime `p` and `n > 0`, then every `j ∈ [1, L]`
satisfies `j ≤ Nat.log p (2 * n)` and `n % p ^ j = p ^ j - 1`, hence
`p ^ j ≤ 2 * (n % p ^ j)`.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R2_H3_R3.H2 := by
  intro n p L hp hn hdvd
  have hsub : Finset.Icc 1 L ⊆
      (Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hjdvd : p ^ j ∣ n + 1 := (pow_dvd_pow p hj.2).trans hdvd
    have hpj_le : p ^ j ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hjdvd
    have hpj_le2n : p ^ j ≤ 2 * n := by omega
    have hj_log : j ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp.one_lt hpj_le2n
    have hpj_ge2 : 2 ≤ p ^ j := by
      have h1 : p ≤ p ^ j := by simpa using Nat.pow_le_pow_right hp.pos hj.1
      have hp2 : 2 ≤ p := hp.two_le
      omega
    obtain ⟨q, hq⟩ := hjdvd
    have hq_pos : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with rfl | hqp
      · simp at hq
      · exact hqp
    have hn_eq : n = p ^ j * (q - 1) + (p ^ j - 1) := by
      have hmul : p ^ j * (q - 1) + p ^ j = p ^ j * q := by
        rw [← Nat.mul_succ]
        congr 1
        omega
      omega
    have hmod : n % p ^ j = p ^ j - 1 := by
      rw [hn_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    refine ⟨⟨hj.1, hj_log⟩, ?_⟩
    rw [hmod]
    omega
  have hcard := Finset.card_le_card hsub
  simpa [Nat.card_Icc] using hcard
