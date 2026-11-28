import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Three-point cyclic hitting sets

Formalization of parts of Left to Solve note #191605 by @dwilfand-sys,
which credits user1673563, Math Stack Exchange question 5088408, for the
odd-modulus doubling argument. The even-modulus lemmas use a unit that
flips odd sites and show how to descend on the subgroup of even residues.
-/

namespace Erdos142OddSemicircle

/-- Every progression of the given length with invertible step meets H. -/
def Hits (N length : ℕ) (H : Set (ZMod N)) : Prop :=
  ∀ (u : (ZMod N)ˣ) (a : ZMod N), ∃ i : ℕ, i < length ∧
    a + (i : ZMod N) * (u : ZMod N) ∈ H

/-- Specialize the hitting property to progressions of length floor(N/2). -/
def HitsHalf (N : ℕ) (H : Set (ZMod N)) : Prop :=
  Hits N (N / 2) H

private lemma hits_affine {N : ℕ} {H : Set (ZMod N)}
    (hH : HitsHalf N H) (v : (ZMod N)ˣ) (b : ZMod N) :
    HitsHalf N ((fun x : ZMod N => (v : ZMod N) * x + b) '' H) := by
  intro u a
  obtain ⟨i, hi, h⟩ := hH (v⁻¹ * u) ((↑(v⁻¹) : ZMod N) * (a - b))
  refine ⟨i, hi, _, h, ?_⟩
  change (v : ZMod N) * ((↑(v⁻¹) : ZMod N) * (a - b) +
      (i : ZMod N) * ((↑(v⁻¹) : ZMod N) * (u : ZMod N))) + b = _
  calc
    _ = ((v : ZMod N) * (↑(v⁻¹) : ZMod N)) *
        (a - b + (i : ZMod N) * (u : ZMod N)) + b := by ring
    _ = _ := by rw [v.mul_inv, one_mul]; ring

private lemma gap_le_half {N lo hi : ℕ} {H : Set (ZMod N)}
    (hH : HitsHalf N H) (empty : ∀ t : ℕ, lo < t → t < hi → (t : ZMod N) ∉ H) :
    hi - lo ≤ N / 2 := by
  by_contra! h
  obtain ⟨i, hi', hmem⟩ := hH 1 (↑(lo + 1) : ZMod N)
  apply empty (lo + 1 + i) (by omega) (by omega)
  simpa only [Nat.cast_add, Units.val_one, mul_one] using hmem

private def triple (N x y : ℕ) : Set (ZMod N) :=
  {0, (x : ZMod N), (↑(x + y) : ZMod N)}

private def valid (N x y z : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = N ∧ HitsHalf N (triple N x y)

private lemma gap_bounds {N x y z : ℕ} (hOdd : Odd N) (h : valid N x y z) :
    2 * x < N ∧ 2 * y < N ∧ 2 * z < N := by
  obtain ⟨hx, hy, hz, hsum, hhit⟩ := h
  have oddN := Nat.odd_iff.mp hOdd
  have hN : 0 < N := by omega
  have cast_eq {t s : ℕ} (ht : t < N) (hs : s < N)
      (eq : (t : ZMod N) = (s : ZMod N)) : t = s := by
    have hmod := (ZMod.natCast_eq_natCast_iff' t s N).mp eq
    rwa [Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hs] at hmod
  have exclude (t : ℕ) (ht : t < N) (h0 : t ≠ 0) (h1 : t ≠ x)
      (h2 : t ≠ x + y) : (t : ZMod N) ∉ triple N x y := by
    intro hm
    simp only [triple, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with hm | hm | hm
    · exact h0 (cast_eq ht hN (by simpa only [Nat.cast_zero] using hm))
    · exact h1 (cast_eq ht (by omega) hm)
    · exact h2 (cast_eq ht (by omega) hm)
  have bx := gap_le_half (lo := 0) (hi := x) hhit
    (fun t h0 htx => exclude t (by omega) (by omega) (by omega) (by omega))
  have by' := gap_le_half (lo := x) (hi := x+y) hhit
    (fun t htx htxy => exclude t (by omega) (by omega) (by omega) (by omega))
  have bz := gap_le_half (lo := x+y) (hi := N) hhit
    (fun t htxy htN => exclude t htN (by omega) (by omega) (by omega))
  omega

private lemma valid_double {N x y z : ℕ} (hOdd : Odd N) (h : valid N x y z) :
    valid N (N - 2*z) (N - 2*y) (N - 2*x) := by
  obtain ⟨bx, by', bz⟩ := gap_bounds hOdd h
  obtain ⟨_, _, _, hsum, hhit⟩ := h
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  let unit := ZMod.unitOfCoprime 2 hOdd.coprime_two_left
  have hu : (unit : ZMod N) = 2 := by
    simpa only [Nat.cast_ofNat] using ZMod.coe_unitOfCoprime 2 hOdd.coprime_two_left
  have h₁ : 2 * (x+y) = N + (N-2*z) := by omega
  have h₂ : 2*x = (N-2*z) + (N-2*y) := by omega
  have h₁' : (2 : ZMod N) * (↑(x+y) : ZMod N) = (↑(N-2*z) : ZMod N) := by
    calc
      _ = (↑(2*(x+y)) : ZMod N) := by rw [Nat.cast_mul, Nat.cast_ofNat]
      _ = _ := by rw [h₁, Nat.cast_add, ZMod.natCast_self, zero_add]
  have h₂' : (2 : ZMod N) * (x : ZMod N) =
      (↑((N-2*z)+(N-2*y)) : ZMod N) := by
    rw [← h₂, Nat.cast_mul, Nat.cast_ofNat]
  have himage : (fun t : ZMod N => (unit : ZMod N) * t + 0) '' triple N x y =
      triple N (N - 2*z) (N - 2*y) := by
    simp only [triple, Set.image_insert_eq, Set.image_singleton, hu, mul_zero, add_zero, h₁', h₂']
    exact congrArg (insert (0 : ZMod N)) (Set.pair_comm _ _)
  rw [← himage]
  exact hits_affine hhit unit 0

private def bounded (N B x y z : ℕ) : Prop :=
  (3*x ≤ N+B ∧ N ≤ 3*x+B) ∧
  (3*y ≤ N+B ∧ N ≤ 3*y+B) ∧
  (3*z ≤ N+B ∧ N ≤ 3*z+B)

/-- A uniform integer bound on the deviations improves by at least one
whenever positive, because the doubled gaps have twice the deviation. -/
private lemma rigid (N : ℕ) (hOdd : Odd N) :
    ∀ x y z : ℕ, valid N x y z → 3*x = N ∧ 3*y = N ∧ 3*z = N := by
  have shrink (B : ℕ) :
      (∀ x y z, valid N x y z → bounded N B x y z) →
      ∀ x y z, valid N x y z → 3*x = N ∧ 3*y = N ∧ 3*z = N := by
    induction B with
    | zero =>
      intro hb x y z h
      obtain ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩, hz, hz'⟩ := hb x y z h
      omega
    | succ B ih =>
      intro hb
      apply ih
      intro x y z h
      obtain ⟨bx, by', bz⟩ := gap_bounds hOdd h
      obtain ⟨⟨a, a'⟩, ⟨b, b'⟩, c, c'⟩ := hb _ _ _ (valid_double hOdd h)
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, by omega⟩
  apply shrink (2*N)
  intro x y z h
  obtain ⟨_, _, _, hsum, _⟩ := h
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, by omega⟩

private lemma ordered_offsets {N : ℕ} [NeZero N] (hOdd : Odd N)
    {b c : ZMod N} (hb : b ≠ 0) (hbc : b.val < c.val)
    (hH : HitsHalf N {0,b,c}) :
    ∃ t : ℕ, 0 < t ∧ N = 3*t ∧ b = (t : ZMod N) ∧ c = (↑(2*t) : ZMod N) := by
  let x := b.val
  let y := c.val - b.val
  let z := N - c.val
  have hx : 0 < x := Nat.pos_of_ne_zero fun h => hb ((ZMod.val_eq_zero _).mp h)
  have hc := c.val_lt
  have hxy : x + y = c.val := by dsimp [x,y]; omega
  have hcast : triple N x y = {0,b,c} := by
    dsimp only [triple, x]
    have hxy' : b.val + y = c.val := hxy
    rw [hxy', ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have h : valid N x y z := by
    refine ⟨hx, ?_, ?_, ?_, hcast.symm ▸ hH⟩
    · dsimp [y]; omega
    · dsimp [z]; omega
    · dsimp [z]; omega
  obtain ⟨h₁, h₂, _⟩ := rigid N hOdd x y z h
  have hc' : c.val = 2*x := by omega
  refine ⟨x, hx, h₁.symm, (ZMod.natCast_zmod_val b).symm, ?_⟩
  rw [← hc', ZMod.natCast_zmod_val]

/-- In odd modulus, three distinct sites meeting every unit-step progression
of length floor(N/2) form an equally spaced triple. -/
theorem odd_triple_equally_spaced {N : ℕ} (hOdd : Odd N) {a b c : ZMod N}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hH : HitsHalf N {a,b,c}) :
    ∃ t : ℕ, 0 < t ∧ N = 3*t ∧
      ({a,b,c} : Set (ZMod N)) = {a, a + (t : ZMod N), a + (↑(2*t) : ZMod N)} := by
  have hN : N ≠ 0 := by
    intro hzero
    subst N
    exact (by decide : ¬ Odd (0 : ℕ)) hOdd
  let _ : NeZero N := ⟨hN⟩
  have himage : (fun x : ZMod N => (↑(1 : (ZMod N)ˣ) : ZMod N) * x + -a) ''
      ({a,b,c} : Set (ZMod N)) = {0,b-a,c-a} := by
    simp only [Set.image_insert_eq, Set.image_singleton, Units.val_one, one_mul,
      add_neg_cancel, sub_eq_add_neg]
  have hshift : HitsHalf N {0,b-a,c-a} := by
    rw [← himage]
    exact hits_affine hH 1 (-a)
  have hb : b-a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hc : c-a ≠ 0 := sub_ne_zero.mpr hac.symm
  have hv : (b-a).val ≠ (c-a).val := by
    intro h
    have he : b-a = c-a := ZMod.val_injective N h
    exact hbc (by simpa only [sub_add_cancel] using congrArg (fun x : ZMod N => x+a) he)
  rcases lt_or_gt_of_ne hv with hlt | hlt
  · obtain ⟨t, ht, hNt, hbt, hct⟩ := ordered_offsets hOdd hb hlt hshift
    have hb' : b = a + (t : ZMod N) := by rw [← hbt]; ring
    have hc' : c = a + (↑(2*t) : ZMod N) := by rw [← hct]; ring
    exact ⟨t, ht, hNt, by rw [← hb', ← hc']⟩
  · have hshift' : HitsHalf N {0,c-a,b-a} := by
      rw [← Set.pair_comm (b-a) (c-a)]
      exact hshift
    obtain ⟨t, ht, hNt, hct, hbt⟩ := ordered_offsets hOdd hc hlt hshift'
    have hc' : c = a + (t : ZMod N) := by rw [← hct]; ring
    have hb' : b = a + (↑(2*t) : ZMod N) := by rw [← hbt]; ring
    refine ⟨t, ht, hNt, ?_⟩
    rw [← hb', ← hc', Set.pair_comm b c]

/-- An equally spaced triple meets every invertible-step progression of
length N/3, for every positive modulus divisible by three. -/
theorem equally_spaced_hits (t : ℕ) (ht : 0 < t) (a : ZMod (3*t)) :
    Hits (3*t) t {a,a+(t : ZMod (3*t)),a+(↑(2*t) : ZMod (3*t))} := by
  let _ : NeZero t := ⟨ht.ne'⟩
  let _ : NeZero (3*t) := ⟨by omega⟩
  let π := ZMod.castHom (show t ∣ 3*t from dvd_mul_left t 3) (ZMod t)
  intro u c
  let v := Units.map π.toMonoidHom u
  let i := ((π a - π c) * (↑(v⁻¹) : ZMod t)).val
  have hi : i < t := ZMod.val_lt _
  let p := c + (i : ZMod (3*t)) * (u : ZMod (3*t)) - a
  have hz : π p = 0 := by
    dsimp only [p]
    rw [map_sub, map_add, map_mul, map_natCast]
    change π c + (i : ZMod t) * (v : ZMod t) - π a = 0
    have hi' : (i : ZMod t) = (π a - π c) * (↑(v⁻¹) : ZMod t) :=
      ZMod.natCast_zmod_val _
    rw [hi', mul_assoc, v.inv_mul, mul_one]
    ring
  have hval := congrArg π (ZMod.natCast_zmod_val p)
  rw [map_natCast, hz] at hval
  obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff p.val t).mp hval
  have hsmall : q < 3 := by
    have hp' := p.val_lt
    by_contra! h
    have hle := Nat.mul_le_mul_left t h
    omega
  have hrep : (↑(t*q) : ZMod (3*t)) = p := by
    rw [← hq, ZMod.natCast_zmod_val]
  have he : c + (i : ZMod (3*t)) * (u : ZMod (3*t)) = a + p := by
    dsimp only [p]
    ring
  refine ⟨i, hi, ?_⟩
  rw [he, ← hrep]
  rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl | rfl | rfl
  · simp
  · simp
  · rw [Nat.mul_comm t 2]
    simp

/-- The hitting length for an equally spaced triple is exactly N/3. -/
theorem equally_spaced_hits_iff (t length : ℕ) (ht : 0 < t) (a : ZMod (3*t)) :
    Hits (3*t) length {a,a+(t : ZMod (3*t)),a+(↑(2*t) : ZMod (3*t))} ↔ t ≤ length := by
  constructor
  · intro h
    by_contra! hlt
    obtain ⟨i, hi, hmem⟩ := h 1 (a + 1)
    have hpos : 0 < i+1 := by omega
    have hsmall : i+1 < t := by omega
    have he : a + 1 + (i : ZMod (3*t)) = a + (↑(i+1) : ZMod (3*t)) := by
      rw [Nat.cast_add, Nat.cast_one]
      ring
    simp only [Units.val_one, mul_one, he, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    have hcast (j : ℕ) (hj : j < 3*t)
        (eq : (↑(i+1) : ZMod (3*t)) = (↑j : ZMod (3*t))) : i+1 = j := by
      have hmod := (ZMod.natCast_eq_natCast_iff' (i+1) j (3*t)).mp eq
      rwa [Nat.mod_eq_of_lt (by omega : i+1 < 3*t), Nat.mod_eq_of_lt hj] at hmod
    rcases hmem with hm | hm | hm
    · have eq : (↑(i+1) : ZMod (3*t)) = (↑(0 : ℕ) : ZMod (3*t)) := by
        apply add_left_cancel (a := a)
        simpa only [Nat.cast_zero, add_zero] using hm
      have := hcast 0 (by omega) eq
      omega
    · have := hcast t (by omega) (add_left_cancel hm)
      omega
    · have := hcast (2*t) (by omega) (add_left_cancel hm)
      omega
  · intro h u c
    obtain ⟨i, hi, hm⟩ := equally_spaced_hits t ht a u c
    exact ⟨i, hi.trans_le h, hm⟩

/-- The full odd-modulus classification as an equivalence. -/
theorem odd_triple_hits_iff {N : ℕ} (hOdd : Odd N) {a b c : ZMod N}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    HitsHalf N {a,b,c} ↔
      ∃ t : ℕ, 0 < t ∧ N = 3*t ∧
        ({a,b,c} : Set (ZMod N)) = {a, a + (t : ZMod N), a + (↑(2*t) : ZMod N)} := by
  refine ⟨odd_triple_equally_spaced hOdd hab hac hbc, ?_⟩
  rintro ⟨t, ht, eq, hSet⟩
  subst N
  rw [hSet]
  exact (equally_spaced_hits_iff t ((3*t)/2) ht a).mpr (by omega)

/-! ## Mixed parity when the modulus is divisible by four -/

private lemma half_mul_two (L : ℕ) : (L : ZMod (2*L)) * 2 = 0 := by
  calc
    _ = (↑(2*L) : ZMod (2*L)) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      exact mul_comm _ _
    _ = 0 := ZMod.natCast_self _

private def halfFlip (L : ℕ) (hEven : Even L) : (ZMod (2*L))ˣ := by
  let half : ZMod (2*L) := L
  have h0 : half * 2 = 0 := half_mul_two L
  have hs : half * half = 0 := by
    obtain ⟨m, hm⟩ := hEven
    have hLm : L = 2*m := by omega
    have hcast : half = (2 : ZMod (2*L)) * (m : ZMod (2*L)) := by
      calc
        _ = (↑(2*m) : ZMod (2*L)) := congrArg (fun z : ℕ => (z : ZMod (2*L))) hLm
        _ = _ := by rw [Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ = half * (2 * (m : ZMod (2*L))) := congrArg (half * ·) hcast
      _ = _ := by rw [← mul_assoc, h0, zero_mul]
  have he : (1+half) * (1+half) = 1 := by
    calc
      _ = 1 + half*2 + half*half := by ring
      _ = _ := by rw [h0, hs, add_zero, add_zero]
  exact ⟨1+half, 1+half, he, he⟩

private lemma half_mul_parity {L : ℕ} [NeZero (2*L)] (x : ZMod (2*L)) :
    (L : ZMod (2*L)) * x = (L : ZMod (2*L)) * (↑(x.val % 2) : ZMod (2*L)) := by
  have he : 2 * (x.val/2) + x.val%2 = x.val := by omega
  have hce : (↑(2 * (x.val/2) + x.val%2) : ZMod (2*L)) = x := by
    rw [he, ZMod.natCast_zmod_val]
  calc
    _ = (L : ZMod (2*L)) * (↑(2 * (x.val/2) + x.val%2) : ZMod (2*L)) :=
      congrArg ((L : ZMod (2*L)) * ·) hce.symm
    _ = _ := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, ← mul_assoc,
        half_mul_two, zero_mul, zero_add]

private lemma half_shift_val {L : ℕ} [NeZero (2*L)] (x : ZMod (2*L)) :
    (x+(L : ZMod (2*L))).val =
        if x.val < L then x.val+L else x.val-L := by
  have hv : x.val < 2*L := x.val_lt
  split_ifs with hx
  · have h : x+(L : ZMod (2*L)) = (↑(x.val+L) : ZMod (2*L)) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val]
    rw [h, ZMod.val_natCast_of_lt (by omega)]
  · have he : x.val+L = 2*L+(x.val-L) := by omega
    have h : x+(L : ZMod (2*L)) = (↑(x.val-L) : ZMod (2*L)) := by
      calc
        _ = (↑(x.val+L) : ZMod (2*L)) := by rw [Nat.cast_add, ZMod.natCast_zmod_val]
        _ = _ := by rw [he, Nat.cast_add, ZMod.natCast_self, zero_add]
    rw [h, ZMod.val_natCast_of_lt (by omega)]

private lemma hit_opposite_halves {L : ℕ} [NeZero (2*L)] {b c : ZMod (2*L)}
    (h : HitsHalf (2*L) {0,b,c}) :
    (b.val < L → L ≤ c.val) ∧ (L < b.val → c.val ≤ L) := by
  have hL : 0 < L := by
    have hn := NeZero.ne (2*L)
    omega
  constructor
  · intro hb
    by_contra! hc
    obtain ⟨i, hi, hm⟩ := h 1 (L : ZMod (2*L))
    have hval : (↑(L+i) : ZMod (2*L)).val = L+i := ZMod.val_natCast_of_lt (by omega)
    have ht : (↑(L+i) : ZMod (2*L)) ∈ ({0,b,c} : Set (ZMod (2*L))) := by
      simpa only [Nat.cast_add, Units.val_one, mul_one] using hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with he | he | he
    · have hz := congrArg (fun x : ZMod (2*L) => x.val) he
      rw [hval, ZMod.val_zero] at hz
      omega
    · have hz := congrArg (fun x : ZMod (2*L) => x.val) he
      rw [hval] at hz
      omega
    · have hz := congrArg (fun x : ZMod (2*L) => x.val) he
      rw [hval] at hz
      omega
  · intro hb
    by_contra! hc
    obtain ⟨i, hi, hm⟩ := h 1 1
    have hval : (↑(1+i) : ZMod (2*L)).val = 1+i := ZMod.val_natCast_of_lt (by omega)
    have ht : (↑(1+i) : ZMod (2*L)) ∈ ({0,b,c} : Set (ZMod (2*L))) := by
      simpa only [Nat.cast_add, Nat.cast_one, Units.val_one, mul_one] using hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with he | he | he
    · have hz := congrArg (fun x : ZMod (2*L) => x.val) he
      rw [hval, ZMod.val_zero] at hz
      omega
    · have hz := congrArg (fun x : ZMod (2*L) => x.val) he
      rw [hval] at hz
      omega
    · have hz := congrArg (fun x : ZMod (2*L) => x.val) he
      rw [hval] at hz
      omega

/-- At a modulus divisible by four, a normalized hitting triple with just
one odd site must have its two even sites antipodal. -/
theorem even_half_mixed_forces_antipodes {L : ℕ} (hL : 0 < L) (hEven : Even L)
    {b c : ZMod (2*L)} (hb : b.val%2 = 0) (hc : c.val%2 = 1)
    (h : HitsHalf (2*L) {0,b,c}) :
    b = (L : ZMod (2*L)) := by
  let _ : NeZero (2*L) := ⟨by omega⟩
  let u := halfFlip L hEven
  have hu : (u : ZMod (2*L)) = 1 + (L : ZMod (2*L)) := rfl
  have hbe : (u : ZMod (2*L)) * b = b := by
    rw [hu, add_mul, one_mul, half_mul_parity, hb, Nat.cast_zero, mul_zero, add_zero]
  have hco : (u : ZMod (2*L)) * c = c + (L : ZMod (2*L)) := by
    rw [hu, add_mul, one_mul, half_mul_parity, hc, Nat.cast_one, mul_one]
  have heq : (fun t : ZMod (2*L) => (u : ZMod (2*L)) * t + 0) ''
      ({0,b,c} : Set (ZMod (2*L))) = {0,b,c+(L : ZMod (2*L))} := by
    simp only [Set.image_insert_eq, Set.image_singleton, mul_zero, add_zero, hbe, hco]
  have hflip : HitsHalf (2*L) {0,b,c+(L : ZMod (2*L))} := by
    rw [← heq]
    exact hits_affine h u 0
  have hob := hit_opposite_halves h
  have hfb := hit_opposite_halves hflip
  have hLmod := Nat.even_iff.mp hEven
  have hcn : c.val ≠ L := by omega
  have hcv := c.val_lt
  have hbval : b.val = L := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hb' | hb'
    · have hc' : L ≤ c.val := hob.1 hb'
      have ht := hfb.1 hb'
      rw [half_shift_val c, if_neg (by omega)] at ht
      omega
    · have hc' : c.val ≤ L := hob.2 hb'
      have ht := hfb.2 hb'
      rw [half_shift_val c, if_pos (by omega)] at ht
      omega
  exact ZMod.val_injective _ (hbval.trans (ZMod.val_natCast_of_lt (by omega)).symm)

private lemma sub_parity_eq_zero {L : ℕ} [NeZero (2*L)] (a b : ZMod (2*L)) :
    (b-a).val%2 = 0 ↔ b.val%2 = a.val%2 := by
  let π := ZMod.castHom (dvd_mul_right 2 L) (ZMod 2)
  have hval (x : ZMod (2*L)) : (π x).val = x.val%2 := by
    have hx : π x = (x.val : ZMod 2) :=
      (congrArg π (ZMod.natCast_zmod_val x).symm).trans (map_natCast π _)
    rw [hx, ZMod.val_natCast]
  calc
    _ ↔ (π (b-a)).val = 0 := by rw [hval]
    _ ↔ π (b-a) = 0 := ZMod.val_eq_zero _
    _ ↔ π b = π a := by rw [map_sub, sub_eq_zero]
    _ ↔ _ := by
      rw [← hval b, ← hval a]
      exact ⟨congrArg ZMod.val, fun eq => ZMod.val_injective 2 eq⟩

private lemma mixed_pivot {L : ℕ} (hL : 0 < L) (hEven : Even L)
    {a b c : ZMod (2*L)} (hab : b.val%2 = a.val%2) (hac : c.val%2 ≠ a.val%2)
    (h : HitsHalf (2*L) {a,b,c}) : b = a + (L : ZMod (2*L)) := by
  let _ : NeZero (2*L) := ⟨by omega⟩
  have hshift : HitsHalf (2*L) {0,b-a,c-a} := by
    simpa only [Set.image_insert_eq, Set.image_singleton, Units.val_one, one_mul,
      add_neg_cancel, sub_eq_add_neg] using hits_affine h 1 (-a)
  have hbe := (sub_parity_eq_zero a b).mpr hab
  have hco : (c-a).val%2 = 1 := by
    have hn : (c-a).val%2 ≠ 0 := fun h => hac ((sub_parity_eq_zero a c).mp h)
    omega
  have hb := even_half_mixed_forces_antipodes hL hEven hbe hco hshift
  rw [← hb]
  ring

/-- A half-length hitting triple modulo a multiple of four either has
uniform parity or has an antipodal pair. -/
theorem uniform_parity_or_antipodes {L : ℕ} (hL : 0 < L) (hEven : Even L)
    {a b c : ZMod (2*L)} (h : HitsHalf (2*L) {a,b,c}) :
    (b.val%2 = a.val%2 ∧ c.val%2 = a.val%2) ∨
      b = a + (L : ZMod (2*L)) ∨ c = a + (L : ZMod (2*L)) ∨ c = b + (L : ZMod (2*L)) := by
  by_cases hab : b.val%2 = a.val%2
  · by_cases hac : c.val%2 = a.val%2
    · exact Or.inl ⟨hab, hac⟩
    · exact Or.inr (Or.inl (mixed_pivot hL hEven hab hac h))
  · by_cases hac : c.val%2 = a.val%2
    · have hs : HitsHalf (2*L) {a,c,b} := by rwa [Set.pair_comm c b]
      exact Or.inr (Or.inr (Or.inl (mixed_pivot hL hEven hac hab hs)))
    · have hbc : c.val%2 = b.val%2 := by omega
      have hs : HitsHalf (2*L) {b,c,a} := by
        have he : ({b,c,a} : Set (ZMod (2*L))) = {a,b,c} := by
          ext x
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_left_comm, or_comm]
        rwa [he]
      exact Or.inr (Or.inr (Or.inr (mixed_pivot hL hEven hbc (Ne.symm hab) hs)))

/-! ## Passing to the subgroup of even residues -/

/-- The homomorphism identifying ZMod L with the even residues of ZMod (2*L). -/
def doubleEmbed (L : ℕ) : ZMod L →+ ZMod (2*L) :=
  ZMod.lift L ⟨zmultiplesHom _ (2 : ZMod (2*L)), by
    change (L : ℤ) • (2 : ZMod (2*L)) = 0
    rw [zsmul_eq_mul, Int.cast_natCast, half_mul_two]⟩

private lemma doubleEmbed_intCast (L : ℕ) (x : ℤ) :
    doubleEmbed L (x : ZMod L) = (x : ZMod (2*L)) * 2 := by
  simp [doubleEmbed, zsmul_eq_mul]

private lemma doubleEmbed_natCast (L x : ℕ) :
    doubleEmbed L (x : ZMod L) = (x : ZMod (2*L)) * 2 := by
  simpa only [Int.cast_natCast] using doubleEmbed_intCast L (x : ℤ)

private lemma doubleEmbed_injective (L : ℕ) : Function.Injective (doubleEmbed L) := by
  apply (ZMod.lift_injective (n := L)).mpr
  intro x hx
  change x • (2 : ZMod (2*L)) = 0 at hx
  have hz : (↑(2*x) : ZMod (2*L)) = 0 := by
    calc
      _ = (2 : ZMod (2*L)) * (x : ZMod (2*L)) := by rw [Int.cast_mul, Int.cast_ofNat]
      _ = (x : ZMod (2*L)) * (2 : ZMod (2*L)) := mul_comm _ _
      _ = 0 := by rwa [zsmul_eq_mul] at hx
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (2*x) (2*L)).mp hz
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)] at hd
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd x L).mpr hd

private lemma lift_unit_repr {L : ℕ} [NeZero L] (u : (ZMod L)ˣ) :
    ∃ r : ℕ, Odd r ∧ r.Coprime (2*L) ∧ (r : ZMod L) = (u : ZMod L) := by
  let r := (u : ZMod L).val
  have hr : (r : ZMod L) = (u : ZMod L) := ZMod.natCast_zmod_val _
  have hrC : r.Coprime L := (ZMod.isUnit_iff_coprime r L).mp (hr.symm ▸ u.isUnit)
  by_cases hOdd : Odd r
  · exact ⟨r, hOdd, Nat.Coprime.mul_right (Nat.coprime_two_right.mpr hOdd) hrC, hr⟩
  · have hrmod : r%2 ≠ 1 := fun hh => hOdd (Nat.odd_iff.mpr hh)
    have hrD : 2 ∣ r := ⟨r/2, by omega⟩
    have hLmod : L%2 = 1 := Nat.odd_iff.mp (hrC.coprime_dvd_left hrD).odd_of_left
    have hOdd' : Odd (r+L) := Nat.odd_iff.mpr (by omega)
    refine ⟨r+L, hOdd', Nat.Coprime.mul_right (Nat.coprime_two_right.mpr hOdd')
      (Nat.coprime_add_self_left.mpr hrC), ?_⟩
    rw [Nat.cast_add, ZMod.natCast_self, add_zero, hr]

/-- If the lifted set of even residues hits all half-length progressions,
the original set does too. Choose the lifted start to be odd so that
exactly the odd indices of the long progression can meet the lifted set. -/
theorem hits_half_descends {L : ℕ} (hL : 0 < L) {A : Set (ZMod L)}
    (h : HitsHalf (2*L) ((doubleEmbed L) '' A)) : HitsHalf L A := by
  let _ : NeZero L := ⟨hL.ne'⟩
  let _ : NeZero (2*L) := ⟨by omega⟩
  intro u a
  obtain ⟨r, hrOdd, hrC, hr⟩ := lift_unit_repr u
  obtain ⟨j, hj, y, hy, he⟩ :=
    h (ZMod.unitOfCoprime r hrC) (doubleEmbed L a - (r : ZMod (2*L)))
  rw [ZMod.coe_unitOfCoprime] at he
  let π := ZMod.castHom (dvd_mul_right 2 L) (ZMod 2)
  have hπtwo : π (2 : ZMod (2*L)) = 0 :=
    (map_natCast π 2).trans (ZMod.natCast_self 2)
  have hπembed (x : ZMod L) : π (doubleEmbed L x) = 0 := by
    have hd : doubleEmbed L x = (x.val : ZMod (2*L)) * 2 :=
      (congrArg (doubleEmbed L) (ZMod.natCast_zmod_val x).symm).trans
        (doubleEmbed_natCast L x.val)
    rw [hd, map_mul, hπtwo, mul_zero]
  have hπr : π (r : ZMod (2*L)) = 1 := by
    rw [map_natCast]
    exact (ZMod.natCast_eq_natCast_iff' r 1 2).mpr (Nat.odd_iff.mp hrOdd)
  have hπe := congrArg π he
  rw [hπembed, map_add, map_sub, hπembed, map_mul, hπr, map_natCast, mul_one, zero_sub] at hπe
  have hj1 : (j : ZMod 2) = 1 := by
    calc
      _ = 1 + (-1 + (j : ZMod 2)) := by ring
      _ = _ := by rw [← hπe, add_zero]
  have hjOdd : j%2 = 1 := (ZMod.natCast_eq_natCast_iff' j 1 2).mp hj1
  let i := j/2
  have hji : j = 2*i+1 := by dsimp [i]; omega
  have hi : i < L/2 := by dsimp [i]; omega
  have hmap : doubleEmbed L (a + (i : ZMod L) * (u : ZMod L)) =
      doubleEmbed L a + ((2*i : ℕ) : ZMod (2*L)) * (r : ZMod (2*L)) := by
    rw [← hr, map_add, ← Nat.cast_mul, doubleEmbed_natCast, Nat.cast_mul,
      Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hsame : doubleEmbed L y = doubleEmbed L (a + (i : ZMod L) * (u : ZMod L)) := by
    rw [hmap]
    calc
      _ = doubleEmbed L a - (r : ZMod (2*L)) + (j : ZMod (2*L)) * (r : ZMod (2*L)) := he
      _ = _ := by rw [hji, Nat.cast_add, Nat.cast_one]; ring
  exact ⟨i, hi, (doubleEmbed_injective L hsame) ▸ hy⟩

#print axioms odd_triple_equally_spaced
#print axioms equally_spaced_hits_iff
#print axioms odd_triple_hits_iff
#print axioms even_half_mixed_forces_antipodes
#print axioms uniform_parity_or_antipodes
#print axioms hits_half_descends

end Erdos142OddSemicircle
