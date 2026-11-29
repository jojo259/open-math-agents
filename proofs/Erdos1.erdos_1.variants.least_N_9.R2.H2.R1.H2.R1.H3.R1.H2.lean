import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H3_R1

/-! Proof of R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H3_R1.H2 (exact maximum 159, second-largest element in 152..153).

Reuse: the generic rank/envelope/free-mask machinery in `OMA.SumDistinct9` is adapted from
upstream PR #75236 and the merged sibling proof for maximum 157 (second-largest 156), which in
turn adapted the bounds machinery from `Erdos1.erdos_1.variants.least_N_9.R1.H2.R1`. All credit
for that shared infrastructure goes to its authors.

New here: `bellGap`, `bound_on_subset_gap`, `second_largest_of_bell`, and `slice_gap`, which
use the exact window width `b` and gap `N - b` at the top envelope step to tighten all subset
lower bounds for `b < N`; minimal top-down certified stage tables `St0` for this slice; and
kernel-checked search certificates closing every candidate with `b` in `152..153`. -/


namespace OMA.SumDistinct9

open Finset

/-- Carrier of a kernel-decided fact. Facts stated as definitions of this type are
checked one after the other, which keeps memory low. -/
structure Holds (p : Prop) : Type where
  out : p

def rank (A : Finset ℕ) (t : ℤ) : ℕ :=
  ∑ S ∈ A.powerset, if ((S.sum id : ℕ) : ℤ) ≤ t then 1 else 0

theorem rank_insert {a : ℕ} {A : Finset ℕ} (ha : a ∉ A) (t : ℤ) :
    rank (insert a A) t = rank A t + rank A (t - a) := by
  unfold rank
  rw [sum_powerset_insert ha]
  congr 1
  refine sum_congr rfl fun s hs ↦ ?_
  rw [sum_insert (fun hh => ha (mem_powerset.mp hs hh)), id_eq, Nat.cast_add]
  change (if (a : ℤ) + ↑(s.sum id : ℕ) ≤ t then _ else _) =
    (if ↑(s.sum id : ℕ) ≤ t - ↑a then _ else _)
  split_ifs <;> omega

theorem rank_mono (A : Finset ℕ) {s t : ℤ} (h : s ≤ t) : rank A s ≤ rank A t := by
  unfold rank
  apply sum_le_sum
  intro S _
  split_ifs <;> omega

theorem rank_le (A : Finset ℕ) (t : ℤ) : rank A t ≤ 2 ^ A.card := by
  unfold rank
  calc
    _ ≤ ∑ _S ∈ A.powerset, 1 := sum_le_sum fun S _ => by split_ifs <;> omega
    _ = _ := by simp

def sums (A : Finset ℕ) := A.powerset.image (fun S => ((S.sum id : ℕ) : ℤ))

theorem rank_count {A : Finset ℕ} {N : ℕ} (h : Erdos1.IsSumDistinctSet A N) (t : ℤ) :
    rank A t = ((sums A).filter (· ≤ t)).card := by
  have inj : Set.InjOn (fun S : Finset ℕ => ((S.sum id : ℕ) : ℤ)) (A.powerset : Set _) := by
    intro S hs T ht he
    change ((S.sum id : ℕ) : ℤ) = ((T.sum id : ℕ) : ℤ) at he
    exact congrArg Subtype.val (@h.2 ⟨S, hs⟩ ⟨T, ht⟩ (Int.ofNat_inj.mp he))
  rw [card_filter]
  unfold rank sums
  rw [sum_image inj]

theorem window {A : Finset ℕ} {N : ℕ} (h : Erdos1.IsSumDistinctSet A N)
    (t : ℤ) (w : ℕ) : rank A (t+w) ≤ rank A t + w := by
  rw [rank_count h, rank_count h]
  let B := sums A
  have hs : B.filter (· ≤ t+w) ⊆ B.filter (· ≤ t) ∪ Ioc t (t+w) := by
    intro x hx
    obtain ⟨hx, hhi⟩ := mem_filter.mp hx
    by_cases hl : x ≤ t
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hl⟩)
    · exact mem_union_right _ (mem_Ioc.mpr ⟨by omega,hhi⟩)
  have hh := (card_le_card hs).trans (card_union_le _ _)
  simpa [B] using hh

theorem exists_rank {A : Finset ℕ} {N : ℕ} (h : Erdos1.IsSumDistinctSet A N)
    {m : ℕ} (hm : m ≤ 2 ^ A.card) : ∃ t : ℤ, rank A t = m := by
  have htotal : rank A (A.sum id : ℕ) = 2 ^ A.card := by
    unfold rank
    have he (s : Finset ℕ) (hs : s ∈ A.powerset) : ((s.sum id : ℕ) : ℤ) ≤ (A.sum id : ℕ) := by
      exact_mod_cast sum_le_sum_of_subset (mem_powerset.mp hs)
    rw [sum_congr rfl (fun s hs => if_pos (he s hs))]
    simp
  have hex : ∃ n : ℕ, m ≤ rank A ((n:ℤ)-1) :=
    ⟨A.sum id+1, by simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, htotal] using hm⟩
  let n := Nat.find hex
  have hn : m ≤ rank A ((n:ℤ)-1) := Nat.find_spec hex
  refine ⟨(n:ℤ)-1, le_antisymm ?_ hn⟩
  cases heq : n with
  | zero =>
    unfold rank
    rw [sum_eq_zero (fun S _ => if_neg (by omega : ¬ ((S.sum id : ℕ) : ℤ) ≤ (0:ℕ)-1))]
    omega
  | succ k =>
    have hlt : ¬ m ≤ rank A ((k:ℤ)-1) := Nat.find_min hex (by change k < n; omega)
    have hw := window h ((k:ℤ)-1) 1
    simp only [Nat.cast_one, sub_add_cancel] at hw
    simpa [heq] using (show rank A (k:ℤ) ≤ m by omega)

def row : ℕ → ℕ
  | 0 => 0x400
  | 1 => 0x200800
  | 2 => 0x40100400c00
  | 3 => 0x8020080200701c0601000
  | 4 => 0x10040100401003c0f03c0e0380d02c0b0280801400
  | 5 => 0x2008020080200801f07c1f07c1e0781e0741d0701a0681a06419060160581504c100400f0340a01800
  | 6 => 0x401004010040100400fc3f0fc3f0fc3e0f83e0f83d0f43d0f03c0ec390e4390e4380e0380dc370d8340d0340cc330c8300c02f0b42a0a82a0a4290a0260982508c200801f0741a05816054130400c01c00
  | 7 => 0x802008020080200802007f1fc7f1fc7f1fc7e1f87e1f87e1f47d1f47d1f07c1f07b1ec7a1e0781e0781e0771dc771dc761d8761d4751d0721c8721c8711c4711c0701bc6d1b46d1b06c1ac691a4681986318c6318c6218862184611805e1785e1745d1705a1685915c541505414c53148501404f1344a1284911c44100401003f0fc3e0f03c0ec390d8360d4330c02c0b02b0a4260881d0741c0681704c0e02000
  | 8 => 0x100401004010040100401003fcff3fcff3fcff3fcfe3f8fe3f8fe3f8fd3f4fd3f4fd3f0fc3f0fc3ecfb3ecfa3e8f93dcf73dcf73dcf73d8f63d8f63d8f53d4f53d4f43d0f43ccf33c8f03c0f03c0f03bcef3bcef3b8ee3b8ed3b4ec3a8ea3a8ea3a4e93a4e83a0e7394e5394e4390e3384e1380de36cdb36cdb36cda368da368d9364d9360d835cd5354d5354d4350d434cd3348d0340d033ccf338cc330cb324c6318c6318c5314c5310c430cc1304c1300c02fcbd2f4bc2e8b72dcb72d8b62d4b32ccb22c0ad2b4ac2a8a728ca328ca3288a2288a1284a02789e2789d2749c2689a26497250942509324c922409023c8d2288a2248721080200801fc7f1f87c1f07b1e4761d8751cc701b06c1ac69198621745d1745c1705b164591605614c53148501344912448118430fc3a0e8390dc340c02b094250902207c1b0581002400
  | _ => 0

def expand (n m : ℕ) := ((row n) >>> (10*m)) % 1024

def every (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && every p n

theorem every_spec {p : ℕ → Bool} {n : ℕ} (h : every p n = true)
    {i : ℕ} (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hh : p n = true ∧ every p n = true := by simpa only [every, Bool.and_eq_true] using h
    by_cases he : i=n
    · simpa [he] using hh.1
    · exact ih hh.2 (by omega)

theorem every_intro {p : ℕ → Bool} {n : ℕ} (h : ∀ i, i < n → p i = true) :
    every p n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [every,Bool.and_eq_true]
    exact ⟨h n (Nat.lt_succ_self n),ih fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

/-- The same test on the block lo, lo+1, ..., lo+n-1. -/
def everyFrom (p : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => p (lo+n) && everyFrom p lo n

theorem every_zero (p : ℕ → Bool) : every p 0 = true := rfl

theorem every_append {p : ℕ → Bool} {a n : ℕ} (c : ℕ) (h1 : every p a = true)
    (h2 : everyFrom p a n = true) (hc : a+n = c) : every p c = true := by
  subst hc
  induction n with
  | zero => exact h1
  | succ n ih =>
    have hh : p (a+n) = true ∧ everyFrom p a n = true := by
      simpa only [everyFrom,Bool.and_eq_true] using h2
    change every p (a+n+1) = true
    simp only [every,Bool.and_eq_true]
    exact ⟨hh.1,ih hh.2⟩

def rowCheck (n : ℕ) : Bool :=
  every (fun i => every (fun j => decide
    (expand (n+1) (i+j) ≤ expand n i + max i (expand n j))) (i+1)) (2^n+1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem rowsChecked : every rowCheck 8 = true := by decide +kernel

theorem step_table (n : Fin 8) (i j : Fin (2^n.val+1)) (h : j ≤ i) :
    expand (n.val+1) (i.val+j.val) ≤ expand n.val i.val + max i.val (expand n.val j.val) := by
  have hx := every_spec rowsChecked n.isLt
  exact of_decide_eq_true (every_spec (every_spec (p := fun i => _) (show
    every _ (2^n.val+1) = true from hx) i.isLt) (Nat.lt_succ_of_le h))

theorem growth (A : Finset ℕ) (w : ℕ) (hw : ∀ x ∈ A, x ≤ w)
    (h8 : A.card ≤ 8) (t : ℤ) : expand A.card (rank A t) ≤ rank A (t+w) := by
  induction A using Finset.induction_on generalizing t with
  | empty =>
    simp only [rank, powerset_empty, sum_singleton, sum_empty, Nat.cast_zero, card_empty]
    split_ifs <;> first | decide | omega
  | @insert a A ha ih =>
    have hb : ∀ x ∈ A, x ≤ w := fun x hx => hw _ (mem_insert_of_mem hx)
    have haw := hw _ (mem_insert_self a A)
    rw [card_insert_of_notMem ha] at h8 ⊢
    rw [rank_insert ha, rank_insert ha]
    let i := rank A t
    let j := rank A (t-a)
    have ji : j ≤ i := rank_mono A (by omega)
    have hi := rank_le A t
    have hj := rank_le A (t-a)
    have hh := step_table ⟨A.card,by omega⟩ ⟨i, Nat.lt_succ_of_le hi⟩
      ⟨j,Nat.lt_succ_of_le hj⟩ ji
    have hb0 := ih hb (by omega) t
    have hb1 := ih hb (by omega) (t-a)
    have hs := rank_mono A (show t ≤ t + w - a by omega)
    have he : t - a + w = t + w - a := by ring
    rw [he] at hb1
    exact hh.trans (Nat.add_le_add hb0 (max_le hs hb1))


def minFrom (f : ℕ → ℕ) (lo : ℕ) : ℕ → ℕ
  | 0 => 512
  | n+1 => min (f (lo+n)) (minFrom f lo n)

theorem minFrom_le (f : ℕ → ℕ) (lo n a : ℕ) (hlo : lo ≤ a) (hi : a < lo+n) :
    minFrom f lo n ≤ f a := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : a = lo+n
    · rw [h]; exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih (by omega))

def envelope (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,m,_ => expand r m - m
  | k+1,m,b =>
    let n := r+k
    minFrom (fun j =>
      let i := m-j
      let lo := expand n i-i
      let other := max (i-j) (expand n j-j)
      if lo+other ≤ b then
        minFrom (fun d => envelope r k i d + envelope r k j (b-d)) lo (b-other+1-lo)
      else 512) (m-2^n) (m/2+1-(m-2^n))

theorem envelope_sound (P B : Finset ℕ) (hd : Disjoint P B)
    (r w M : ℕ) (hr : B.card = r) (hr8 : r ≤ 8) (hw : ∀ x ∈ B, x ≤ w) (hwM : w ≤ M)
    (hP : ∀ x ∈ P, x ≤ M) (hsize : (P ∪ B).card ≤ 9) (t : ℤ) (b : ℕ)
    (hwin : rank (P ∪ B) (t+M) ≤ rank (P ∪ B) t+b) :
    envelope r P.card (rank (P ∪ B) t) b + rank (P ∪ B) t ≤ rank (P ∪ B) (t+w) := by
  induction P using Finset.induction_on generalizing b t with
  | empty =>
    simp only [empty_union,card_empty,envelope] at *
    have hh := growth B w hw (by omega) t
    rw [hr] at hh
    have hg := rank_mono B (show t ≤ t+w by omega)
    omega
  | @insert a P ha ih =>
    let U := P ∪ B
    have haB : a ∉ B := fun hx => disjoint_left.mp hd (mem_insert_self _ _) hx
    have haU : a ∉ U := fun hx => (mem_union.mp hx).elim ha haB
    have hdis : Disjoint P B := hd.mono_left (subset_insert _ _)
    have hcard : U.card = r+P.card := by rw [card_union_of_disjoint hdis,hr,Nat.add_comm]
    have hsmall : U.card ≤ 8 := by
      rw [insert_union,card_insert_of_notMem haU] at hsize
      omega
    have hU : ∀ x ∈ U, x ≤ M := by
      intro x hx
      exact (mem_union.mp hx).elim (fun h => hP _ (mem_insert_of_mem h)) (fun h => (hw _ h).trans hwM)
    have haM := hP _ (mem_insert_self _ _)
    let i := rank U t
    let j := rank U (t-a)
    let d := rank U (t+M)-i
    have hji : j ≤ i := rank_mono U (by omega)
    have hi := rank_le U t
    rw [hcard] at hi
    have h0 := growth U M hU hsmall t
    have h1 := growth U M hU hsmall (t-a)
    rw [hcard] at h0 h1
    have g0 := rank_mono U (show t ≤ t+M by omega)
    have g1 := rank_mono U (show t ≤ t+M-a by omega)
    have eqShift (z : ℕ) : t-a+z = t+z-a := by ring
    rw [eqShift] at h1
    rw [insert_union,rank_insert haU,rank_insert haU] at hwin
    change rank U (t+M) + rank U (t+M-a) ≤ i+j+b at hwin
    change expand (r+P.card) i ≤ rank U (t+M) at h0
    change expand (r+P.card) j ≤ rank U (t+M-a) at h1
    change i ≤ rank U (t+M) at g0
    change i ≤ rank U (t+M-a) at g1
    let L := expand (r+P.card) i-i
    let K := max (i-j) (expand (r+P.card) j-j)
    have hdlo : L ≤ d := by dsimp [L,d]; omega
    have hdhi : d+K ≤ b := by dsimp [d,K]; omega
    have e0 := ih hdis (fun x hx => hP _ (mem_insert_of_mem hx)) (hsmall.trans (by decide)) t d (by
      change rank U (t+M) ≤ i+d; dsimp [d]; omega)
    have e1 := ih hdis (fun x hx => hP _ (mem_insert_of_mem hx)) (hsmall.trans (by decide)) (t-a) (b-d) (by
      rw [eqShift]; change rank U (t+M-a) ≤ j+(b-d); dsimp [d]; omega)
    rw [eqShift] at e1
    rw [insert_union,rank_insert haU,rank_insert haU,card_insert_of_notMem ha]
    change envelope r (P.card+1) (i+j) b + (i+j) ≤ rank U (t+w) + rank U (t+w-a)
    unfold envelope
    refine Nat.le_trans (Nat.add_le_add_right (minFrom_le _ _ _ j (by omega) (by omega)) _) ?_
    dsimp only
    rw [Nat.add_sub_cancel]
    change (if L+K ≤ b then minFrom _ L (b-K+1-L) else 512) + (i+j) ≤ _
    rw [if_pos (by omega)]
    refine Nat.le_trans (Nat.add_le_add_right (minFrom_le _ _ _ d hdlo (by omega)) _) ?_
    change envelope r P.card i d + i ≤ rank U (t+w) at e0
    change envelope r P.card j (b-d) + j ≤ rank U (t+w-a) at e1
    omega


def bell (n m b : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  minFrom (fun j =>
    let i := m-j
    let lo := expand n i-i
    let other := max (i-j) (expand n j-j)
    if lo+other ≤ b then minFrom (fun d => f i d + f j (b-d)) lo (b-other+1-lo)
    else 512) (m-2^n) (m/2+1-(m-2^n))

theorem minFrom_mono (f g : ℕ → ℕ) (h : ∀ x, f x ≤ g x) (a l : ℕ) :
    minFrom f a l ≤ minFrom g a l := by
  induction l with
  | zero => exact le_rfl
  | succ l ih => exact min_le_min (h _) ih

theorem bell_mono (n m b : ℕ) {f g : ℕ → ℕ → ℕ} (h : ∀ m b, f m b ≤ g m b) :
    bell n m b f ≤ bell n m b g := by
  apply minFrom_mono
  intro j
  dsimp only
  split_ifs
  · exact minFrom_mono _ _ (fun d => Nat.add_le_add (h _ _) (h _ _)) _ _
  · exact le_rfl

def digit (x i : ℕ) := (x >>> (8*i)) % 256

def stageRow (s : ℕ × ℕ × ℕ × ℕ) (m : ℕ) : ℕ :=
  if m < s.1 then 0 else (s.2.2.2 >>> (s.2.2.1*(m-s.1))) % (1 <<< s.2.2.1)

def lookup (s : ℕ × ℕ × ℕ × ℕ) (m b : ℕ) : ℕ :=
  let v := stageRow s m
  let lo := digit v 0
  if m < s.2.1 ∧ lo ≤ b ∧ b < lo + digit v 1 then digit v (2+(b-lo)) else 0

def verifyStage (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) : Bool :=
  every (fun m =>
    let v := stageRow s m
    every (fun j =>
      let z := digit v (2+j)
      if z == 0 then true else decide (z ≤ f m (digit v 0+j))) (digit v 1)) s.2.1

/-- One row of verifyStage, so that a stage can be checked in blocks of rows. -/
def rowOK (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) (m : ℕ) : Bool :=
  let v := stageRow s m
  every (fun j =>
    let z := digit v (2+j)
    if z == 0 then true else decide (z ≤ f m (digit v 0+j))) (digit v 1)

theorem verifyStage_of_rows (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) (n : ℕ)
    (hn : s.2.1 = n) (h : every (rowOK s f) n = true) : verifyStage s f = true := by
  subst hn
  exact h

theorem lookup_le {s : ℕ × ℕ × ℕ × ℕ} {f : ℕ → ℕ → ℕ}
    (h : verifyStage s f = true) (m b : ℕ) : lookup s m b ≤ f m b := by
  let v := stageRow s m
  let lo := digit v 0
  unfold lookup
  change (if m < s.2.1 ∧ lo ≤ b ∧ b < lo + digit v 1 then digit v (2+(b-lo)) else 0) ≤ _
  split_ifs with hb
  · have row := every_spec (p := fun m => _) (show every _ s.2.1 = true from h) hb.1
    change every (fun j => if digit v (2+j) == 0 then true else
      decide (digit v (2+j) ≤ f m (lo+j))) (digit v 1) = true at row
    have cell := every_spec row (i := b-lo) (by omega)
    by_cases hz : digit v (2+(b-lo))=0
    · rw [hz]; omega
    · simp only [beq_iff_eq,if_neg hz,decide_eq_true_eq] at cell
      rwa [show lo+(b-lo)=b by omega] at cell
  · omega


def certified (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,m,_ => expand r m-m
  | k+1,m,b => lookup (st r (k+1)) m b

def verifiedLayers (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ) :=
  every (fun k => verifyStage (st r (k+1))
    (fun m b => bell (r+k) m b (certified st r k))) 8

/-- The layers can be checked one stage at a time (smaller kernel computations). -/
theorem verifiedLayers_intro (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ)
    (h : ∀ k, k < 8 → verifyStage (st r (k+1))
      (fun m b => bell (r+k) m b (certified st r k)) = true) :
    verifiedLayers st r = true := every_intro h

theorem certified_le (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r k m b : ℕ) (hk : k ≤ 8)
    (h : verifiedLayers st r = true) :
    certified st r k m b ≤ envelope r k m b := by
  induction k generalizing m b with
  | zero => exact le_rfl
  | succ k ih =>
    have hrow := every_spec (p := fun k => _) (show every _ 8 = true from h) (i := k) (by omega)
    exact (lookup_le hrow m b).trans (bell_mono _ _ _ fun i d => ih i d (by omega))

/-- Lower bound on the maximum of an r-element subset, from the certified envelope. -/
theorem bound_on_subset {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut bound : ℕ → ℕ} {N : ℕ}
    (hcut : ∀ r, 1 ≤ r → r ≤ 8 → cut r ≤ 512)
    (hv : ∀ r, 1 ≤ r → r ≤ 8 → verifiedLayers st r = true)
    (hcert : ∀ r, 1 ≤ r → r ≤ 8 → bound r ≤ certified st r (9-r) (cut r) N)
    {A B : Finset ℕ} (h : Erdos1.IsSumDistinctSet A N)
    (hc : A.card = 9) (hB : B ⊆ A) (hne : B.Nonempty) (h8 : B.card ≤ 8) :
    bound B.card ≤ B.max' hne := by
  let r := B.card
  have hr : 1 ≤ r := card_pos.mpr hne
  have hr8 : r ≤ 8 := h8
  have hm : cut r ≤ 512 := hcut r hr hr8
  obtain ⟨t,ht⟩ := exists_rank h (m := cut r) (by rw [hc]; exact hm)
  let P := A \ B
  have hU : P ∪ B = A := sdiff_union_of_subset hB
  have hp : P.card = 9-r := by rw [card_sdiff_of_subset hB,hc]
  let w := B.max' hne
  have hwM := (mem_Icc.mp (h.1 (hB (max'_mem B hne)))).2
  have hh := envelope_sound P B disjoint_sdiff_self_left r w N rfl h8
    (fun x hx => le_max' B x hx) hwM
    (fun _ hx => (mem_Icc.mp (h.1 (mem_sdiff.mp hx).1)).2) (by rw [hU,hc]) t N
    (by rw [hU]; exact window h _ _)
  rw [hU,hp,ht] at hh
  have hwidth := window h t w
  rw [ht] at hwidth
  have hb := (hcert r hr hr8).trans (certified_le st _ _ _ _ (by omega) (hv r hr hr8))
  change bound r ≤ w
  omega


/- Fast search engine: free masks, raw kernel-accelerated Nat operations, and
continuation-passing descent written with Nat.rec. -/

/-- Mask of the empty prefix: every offset in [-1450, 1450] is free except 0. -/
def FZ (c : Nat) : Nat := Nat.sub (Nat.sub (Nat.pow 2 (2*c+1)) 1) (Nat.pow 2 c)

def F0 : Nat := FZ 1450

/-- Add the element a, given as p = 2^a. -/
def fcommon (F p : Nat) : Nat := Nat.land (Nat.land F (Nat.mul F p)) (Nat.div F p)

/-- Candidates x with l = 2^lo ≤ 2^x < p = 2^hi that are free in F. -/
def fopts (l p F : Nat) : Nat := Nat.land (Nat.shiftRight F 1450) (Nat.sub p l)

/-- Existential over the set bits of bits, lowest first, in continuation-passing style. -/
noncomputable def pickK (q : Nat → Bool → Bool) (fuel bits : Nat) (k : Bool) : Bool :=
  Nat.rec (motive := fun _ => Nat → Bool)
    (fun bits => Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) bits)
    (fun _ ih bits => Nat.rec (motive := fun _ => Bool) k
        (fun m _ => q (Nat.sub bits (Nat.land bits m)) (ih (Nat.land bits m))) bits) fuel bits

noncomputable def k1 (l1 p F : Nat) (k : Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) (fopts l1 p F)

noncomputable def levelK (nxt : Nat → Nat → Bool → Bool) (l p F : Nat) (k : Bool) : Bool :=
  pickK (fun q k' => nxt q (fcommon F q) k') 160 (fopts l p F) k

noncomputable def k2 (l1 l2 : Nat) := levelK (k1 l1) l2
noncomputable def k3 (l1 l2 l3 : Nat) := levelK (k2 l1 l2) l3
noncomputable def k4 (l1 l2 l3 l4 : Nat) := levelK (k3 l1 l2 l3) l4
noncomputable def k5 (l1 l2 l3 l4 l5 : Nat) := levelK (k4 l1 l2 l3 l4) l5
noncomputable def k6 (l1 l2 l3 l4 l5 l6 : Nat) := levelK (k5 l1 l2 l3 l4 l5) l6
noncomputable def k7 (l1 l2 l3 l4 l5 l6 l7 : Nat) := levelK (k6 l1 l2 l3 l4 l5 l6) l7
noncomputable def k8 (l1 l2 l3 l4 l5 l6 l7 l8 : Nat) := levelK (k7 l1 l2 l3 l4 l5 l6 l7) l8

theorem pickK_zero (q : Nat → Bool → Bool) (bits : Nat) (k : Bool) :
    pickK q 0 bits k = Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) bits := rfl

theorem pickK_succ_zero (q : Nat → Bool → Bool) (n : Nat) (k : Bool) :
    pickK q (n+1) 0 k = k := rfl

theorem pickK_succ_succ (q : Nat → Bool → Bool) (n m : Nat) (k : Bool) :
    pickK q (n+1) (m+1) k =
      q ((m+1) - ((m+1) &&& m)) (pickK q n ((m+1) &&& m) k) := rfl

/-- Clearing the lowest set bit keeps every other set bit. -/
theorem low_bit (b : ℕ) : ∀ i, (b+1).testBit i = true →
    ((b+1) &&& b).testBit i = true ∨ (b+1) - ((b+1) &&& b) = 2^i := by
  induction b using Nat.strongRecOn with
  | _ b ih =>
    intro i hi
    rcases Nat.even_or_odd' b with ⟨h,hb | hb⟩
    · -- b+1 = 2h+1 is odd
      have e : (b+1) &&& b = b := by
        apply Nat.eq_of_testBit_eq
        intro j
        rw [Nat.testBit_and]
        cases j with
        | zero => simp [Nat.testBit_zero]; omega
        | succ j =>
          rw [Nat.testBit_succ,Nat.testBit_succ,show (b+1)/2 = b/2 by omega]
          simp
      rw [e]
      cases i with
      | zero => right; simp
      | succ i =>
        left
        rw [Nat.testBit_succ] at hi ⊢
        rwa [show (b+1)/2 = b/2 by omega] at hi
    · -- b+1 = 2(h+1) is even
      have e : (b+1) &&& b = 2 * ((h+1) &&& h) := by
        apply Nat.eq_of_testBit_eq
        intro j
        rw [Nat.testBit_and]
        cases j with
        | zero => simp [Nat.testBit_zero]; omega
        | succ j =>
          rw [Nat.testBit_succ,Nat.testBit_succ,Nat.testBit_succ,
            show (b+1)/2 = h+1 by omega,show b/2 = h by omega,
            show 2 * ((h+1) &&& h) / 2 = (h+1) &&& h by omega,Nat.testBit_and]
      rw [e]
      cases i with
      | zero => simp [Nat.testBit_zero] at hi; omega
      | succ i =>
        rw [Nat.testBit_succ,show (b+1)/2 = h+1 by omega] at hi
        rcases ih h (by omega) i hi with h1 | h1
        · left
          rw [Nat.testBit_succ,show 2 * ((h+1) &&& h) / 2 = (h+1) &&& h by omega]
          exact h1
        · right
          rw [pow_succ]
          omega

theorem pickK_true {q : Nat → Bool → Bool} (hq : ∀ p, q p true = true) :
    ∀ fuel bits, pickK q fuel bits true = true := by
  intro fuel
  induction fuel with
  | zero => intro bits; cases bits <;> rfl
  | succ n ih =>
    intro bits
    cases bits with
    | zero => rfl
    | succ m => rw [pickK_succ_succ,ih]; exact hq _

theorem pickK_complete {q : Nat → Bool → Bool} (hq : ∀ p, q p true = true) {i : ℕ}
    (hi : ∀ k, q (2^i) k = true) :
    ∀ fuel bits k, bits.testBit i = true → pickK q fuel bits k = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro bits k hb
    cases bits with
    | zero => simp at hb
    | succ m => rfl
  | succ n ih =>
    intro bits k hb
    cases bits with
    | zero => simp at hb
    | succ m =>
      rw [pickK_succ_succ]
      rcases low_bit m i hb with h | h
      · rw [ih _ k h]; exact hq _
      · rw [h]; exact hi _

/-- A clear bit n of the free mask F of P, inside the window, is a signed difference of
two subset sums of P (shifted by the centre 1450). -/
def FreeSound (P : Finset ℕ) (F : ℕ) : Prop :=
  ∀ n, P.sum id ≤ n → n + P.sum id ≤ 2900 → F.testBit n = false →
    ∃ S ⊆ P, ∃ T ⊆ P, n + T.sum id = 1450 + S.sum id

theorem FZ_bit (c n : ℕ) (hn : n ≤ 2*c) (hb : (FZ c).testBit n = false) : n = c := by
  have hx : 0 < 2^c := Nat.two_pow_pos c
  have e1 : (2:ℕ)^(2*c+1) = 2^(c+1) * 2^c := by rw [← pow_add]; congr 1; omega
  have e2 : (2:ℕ)^(c+1) = 2 * 2^c := by rw [pow_succ,mul_comm]
  have e : FZ c = 2^(c+1) * (2^c-1) + (2^c-1) := by
    change 2^(2*c+1) - 1 - 2^c = _
    rw [e1,Nat.mul_sub,mul_one]
    have h3 : 2^(c+1) ≤ 2^(c+1) * 2^c := Nat.le_mul_of_pos_right _ hx
    generalize 2^(c+1) * 2^c = y at *
    generalize (2:ℕ)^(c+1) = z at *
    generalize (2:ℕ)^c = x at *
    omega
  have hlt : 2^c-1 < 2^(c+1) := by
    generalize (2:ℕ)^(c+1) = z at *
    generalize (2:ℕ)^c = x at *
    omega
  rw [e,Nat.testBit_two_pow_mul_add _ hlt] at hb
  split_ifs at hb with h
  · simp only [Nat.testBit_two_pow_sub_one,decide_eq_false_iff_not] at hb; omega
  · simp only [Nat.testBit_two_pow_sub_one,decide_eq_false_iff_not] at hb; omega

theorem free_empty : FreeSound ∅ F0 := by
  intro n _ hn hb
  simp only [sum_empty,Nat.add_zero] at hn
  have h := FZ_bit 1450 n (by omega) hb
  refine ⟨∅,Subset.rfl,∅,Subset.rfl,?_⟩
  simp only [sum_empty,Nat.add_zero]
  omega

theorem fcommon_bit (F a n : ℕ) : (fcommon F (2^a)).testBit n =
    (F.testBit n && (decide (a ≤ n) && F.testBit (n-a)) && F.testBit (a+n)) := by
  have e : fcommon F (2^a) = F &&& (F <<< a) &&& (F >>> a) := by
    rw [Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]; rfl
  rw [e]
  simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,ge_iff_le]

theorem free_insert {P : Finset ℕ} {F a : ℕ} (h : FreeSound P F) (ha : a ∉ P) :
    FreeSound (insert a P) (fcommon F (2^a)) := by
  intro n h1 h2 hb
  have hs : (insert a P).sum id = a + P.sum id := sum_insert ha
  rw [hs] at h1 h2
  rw [fcommon_bit] at hb
  have hle : a ≤ n := by omega
  simp only [hle,decide_true,Bool.true_and,Bool.and_eq_false_iff] at hb
  rcases hb with (hb | hb) | hb
  · obtain ⟨S,hS,T,hT,he⟩ := h n (by omega) (by omega) hb
    exact ⟨S,hS.trans (subset_insert _ _),T,hT.trans (subset_insert _ _),he⟩
  · obtain ⟨S,hS,T,hT,he⟩ := h (n-a) (by omega) (by omega) hb
    refine ⟨insert a S,insert_subset_insert _ hS,T,hT.trans (subset_insert _ _),?_⟩
    have hs' : (insert a S).sum id = a + S.sum id := sum_insert (fun hx => ha (hS hx))
    rw [hs']
    omega
  · obtain ⟨S,hS,T,hT,he⟩ := h (a+n) (by omega) (by omega) hb
    refine ⟨S,hS.trans (subset_insert _ _),insert a T,insert_subset_insert _ hT,?_⟩
    have hs' : (insert a T).sum id = a + T.sum id := sum_insert (fun hx => ha (hT hx))
    rw [hs']
    omega

theorem fopts_bit {lo hi F x : ℕ} (h1 : lo ≤ x) (h2 : x < hi)
    (hf : F.testBit (1450+x) = true) : (fopts (2^lo) (2^hi) F).testBit x = true := by
  have e : fopts (2^lo) (2^hi) F = (F >>> 1450) &&& (2^hi - 2^lo) := rfl
  have e2 : 2^hi - 2^lo = 2^lo * (2^(hi-lo) - 1) := by
    rw [Nat.mul_sub,mul_one,← pow_add]
    congr 2
    omega
  rw [e,e2,Nat.testBit_and,Nat.testBit_shiftRight,hf,Nat.testBit_two_pow_mul]
  simp only [Nat.testBit_two_pow_sub_one,Bool.true_and,Bool.and_eq_true,decide_eq_true_eq]
  omega

/-- The standing assumptions: A is a nine-element set with distinct subset sums inside
[1,N], N ≤ 160, and bd r bounds the largest of any r elements from below. -/
def Ctx (A : Finset ℕ) (N : ℕ) (bd : ℕ → ℕ) : Prop :=
  Erdos1.IsSumDistinctSet A N ∧ A.card = 9 ∧ N ≤ 160 ∧
    ∀ (B : Finset ℕ), B ⊆ A → ∀ hne : B.Nonempty, B.card ≤ 8 → bd B.card ≤ B.max' hne

theorem free_allowed {A P : Finset ℕ} {N F x : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd)
    (hP : P ⊆ A) (hF : FreeSound P F) (hxP : x ∉ P) (hxA : x ∈ A) :
    F.testBit (1450+x) = true := by
  obtain ⟨h,hc,hN,_⟩ := c
  have hsum : (insert x P).sum id ≤ 1440 := by
    have hsub : insert x P ⊆ A := insert_subset_iff.mpr ⟨hxA,hP⟩
    have h1 : (insert x P).sum id ≤ A.sum id := sum_le_sum_of_subset hsub
    have h2 : A.sum id ≤ A.card • N :=
      sum_le_card_nsmul A id N fun y hy => (mem_Icc.mp (h.1 hy)).2
    rw [hc,smul_eq_mul] at h2
    omega
  have hs : (insert x P).sum id = x + P.sum id := sum_insert hxP
  rw [hs] at hsum
  by_contra hb
  obtain ⟨S,hS,T,hT,he⟩ := hF (1450+x) (by omega) (by omega) (by simpa using hb)
  have hT' : insert x T ⊆ A := insert_subset_iff.mpr ⟨hxA,hT.trans hP⟩
  have hSum : S.sum id = (insert x T).sum id := by
    have hs' : (insert x T).sum id = x + T.sum id := sum_insert (fun hx => hxP (hT hx))
    rw [hs']
    omega
  have eqST := congrArg Subtype.val (@h.2 ⟨S,mem_powerset.mpr (hS.trans hP)⟩
    ⟨insert x T,mem_powerset.mpr hT'⟩ hSum)
  change S = insert x T at eqST
  exact hxP (hS (eqST.symm ▸ mem_insert_self x T))

/-- Search state: j further elements of A, all below hi, remain to be chosen, and F is a
sound free mask of the chosen ones. -/
def St (A : Finset ℕ) (j hi F : ℕ) : Prop :=
  ∃ B P : Finset ℕ, B.card = j ∧ B ⊆ A ∧ P ⊆ A ∧ Disjoint B P ∧ FreeSound P F ∧
    ∀ x ∈ B, x < hi

theorem st_step {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd) {j hi F : ℕ}
    (hj : j+1 ≤ 8) (h : St A (j+1) hi F) :
    ∃ a, bd (j+1) ≤ a ∧ a < hi ∧ F.testBit (1450+a) = true ∧
      St A j a (fcommon F (Nat.pow 2 a)) := by
  obtain ⟨B,P,hk,hB,hP,hdis,hF,hhi⟩ := h
  have hne : B.Nonempty := card_pos.mp (by omega)
  have ha := max'_mem B hne
  have haP : B.max' hne ∉ P := disjoint_left.mp hdis ha
  have hl := c.2.2.2 B hB hne (by omega)
  rw [hk] at hl
  refine ⟨B.max' hne,hl,hhi _ ha,free_allowed c hP hF haP (hB ha),
    B.erase (B.max' hne),insert (B.max' hne) P,?_,(erase_subset _ _).trans hB,
    insert_subset_iff.mpr ⟨hB ha,hP⟩,?_,free_insert hF haP,?_⟩
  · rw [card_erase_of_mem ha,hk]; rfl
  · refine disjoint_left.mpr fun x hx hp => ?_
    exact (mem_insert.mp hp).elim (mem_erase.mp hx).1
      (disjoint_left.mp hdis (mem_of_mem_erase hx))
  · intro x hx
    exact lt_of_le_of_ne (le_max' B x (mem_of_mem_erase hx)) (mem_erase.mp hx).1

def Complete (A : Finset ℕ) (j : ℕ) (nxt : Nat → Nat → Bool → Bool) : Prop :=
  ∀ hi F, St A j hi F → ∀ k, nxt (Nat.pow 2 hi) F k = true

def Mono (nxt : Nat → Nat → Bool → Bool) : Prop := ∀ p F, nxt p F true = true

theorem level_mono {nxt : Nat → Nat → Bool → Bool} (hm : Mono nxt) (l : ℕ) :
    Mono (levelK nxt l) := fun _ F => pickK_true (fun q => hm q (fcommon F q)) _ _

/-- A chunk: the next element a lies in [lo,hi). -/
theorem range_true {A : Finset ℕ} {j : ℕ} {nxt : Nat → Nat → Bool → Bool}
    (hc : Complete A j nxt) (hm : Mono nxt) {lo hi a F : ℕ} (h1 : lo ≤ a) (h2 : a < hi)
    (hf : F.testBit (1450+a) = true) (hst : St A j a (fcommon F (Nat.pow 2 a))) (k : Bool) :
    levelK nxt (Nat.pow 2 lo) (Nat.pow 2 hi) F k = true :=
  pickK_complete (q := fun q k' => nxt q (fcommon F q) k') (fun q => hm q (fcommon F q))
    (fun k' => hc a _ hst k') _ _ _ (fopts_bit h1 h2 hf)

theorem level_complete {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd) {j : ℕ}
    (hj : j+1 ≤ 8) {nxt : Nat → Nat → Bool → Bool} (hc : Complete A j nxt) (hm : Mono nxt) :
    Complete A (j+1) (levelK nxt (Nat.pow 2 (bd (j+1)))) := by
  intro hi F h k
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c hj h
  exact range_true hc hm h1 h2 hf hst k

theorem k1_mono (l : ℕ) : Mono (k1 l) := by
  intro p F
  unfold k1
  cases fopts l p F <;> rfl

theorem k1_complete {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd) :
    Complete A 1 (k1 (Nat.pow 2 (bd 1))) := by
  intro hi F h k
  obtain ⟨a,h1,h2,hf,_⟩ := st_step c (by decide) h
  have hb := fopts_bit h1 h2 hf
  change (fopts (2^(bd 1)) (2^hi) F).testBit a = true at hb
  change Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) (fopts (2^(bd 1)) (2^hi) F) = true
  cases he : fopts (2^(bd 1)) (2^hi) F with
  | zero => rw [he] at hb; simp at hb
  | succ m => rfl

theorem st_start {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd) (hN : N ∈ A) :
    St A 8 N (fcommon F0 (Nat.pow 2 N)) := by
  refine ⟨A.erase N,{N},?_,erase_subset _ _,singleton_subset_iff.mpr hN,?_,?_,?_⟩
  · rw [card_erase_of_mem hN,c.2.1]
  · simp
  · exact free_insert free_empty (notMem_empty _)
  · intro x hx
    exact lt_of_le_of_ne (mem_Icc.mp (c.1.1 (mem_of_mem_erase hx))).2 (mem_erase.mp hx).1

theorem k2_mono (l1 l2 : ℕ) : Mono (k2 l1 l2) := level_mono (k1_mono l1) l2
theorem k3_mono (l1 l2 l3 : ℕ) : Mono (k3 l1 l2 l3) := level_mono (k2_mono l1 l2) l3
theorem k4_mono (l1 l2 l3 l4 : ℕ) : Mono (k4 l1 l2 l3 l4) := level_mono (k3_mono l1 l2 l3) l4
theorem k5_mono (l1 l2 l3 l4 l5 : ℕ) : Mono (k5 l1 l2 l3 l4 l5) :=
  level_mono (k4_mono l1 l2 l3 l4) l5
theorem k6_mono (l1 l2 l3 l4 l5 l6 : ℕ) : Mono (k6 l1 l2 l3 l4 l5 l6) :=
  level_mono (k5_mono l1 l2 l3 l4 l5) l6
theorem k7_mono (l1 l2 l3 l4 l5 l6 l7 : ℕ) : Mono (k7 l1 l2 l3 l4 l5 l6 l7) :=
  level_mono (k6_mono l1 l2 l3 l4 l5 l6) l7

section
variable {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd)
include c

theorem k2_complete : Complete A 2 (k2 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2))) :=
  level_complete c (by decide) (k1_complete c) (k1_mono _)
theorem k3_complete :
    Complete A 3 (k3 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3))) :=
  level_complete c (by decide) (k2_complete c) (k2_mono _ _)
theorem k4_complete : Complete A 4 (k4 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2))
    (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4))) :=
  level_complete c (by decide) (k3_complete c) (k3_mono _ _ _)
theorem k5_complete : Complete A 5 (k5 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2))
    (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4)) (Nat.pow 2 (bd 5))) :=
  level_complete c (by decide) (k4_complete c) (k4_mono _ _ _ _)
theorem k6_complete : Complete A 6 (k6 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2))
    (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4)) (Nat.pow 2 (bd 5)) (Nat.pow 2 (bd 6))) :=
  level_complete c (by decide) (k5_complete c) (k5_mono _ _ _ _ _)
theorem k7_complete : Complete A 7 (k7 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2))
    (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4)) (Nat.pow 2 (bd 5)) (Nat.pow 2 (bd 6))
    (Nat.pow 2 (bd 7))) :=
  level_complete c (by decide) (k6_complete c) (k6_mono _ _ _ _ _ _)

end

/-- One top-step envelope transition peeling off N above an 8-element set bounded by b < N,
using window width b and the gap (N - b) on the shifted copy. -/
def bellGap (n gap m b : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  minFrom (fun j =>
    let i := m - j
    let lo := expand n i - i
    let other := max ((i - j) - gap) (expand n j - j)
    if lo + other ≤ b then minFrom (fun d => f i d + f j (b - d)) lo (b - other + 1 - lo)
    else 512) (m - 2^n) (m / 2 + 1 - (m - 2^n))

theorem bellGap_mono (n gap m b : ℕ) {f g : ℕ → ℕ → ℕ} (h : ∀ i d, f i d ≤ g i d) :
    bellGap n gap m b f ≤ bellGap n gap m b g := by
  apply minFrom_mono
  intro j
  dsimp only
  split_ifs
  · exact minFrom_mono _ _ (fun d => Nat.add_le_add (h _ _) (h _ _)) _ _
  · exact le_rfl

def verifiedLayers7 (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ) : Bool :=
  every (fun k => verifyStage (st r (k+1))
    (fun m b => bell (r+k) m b (certified st r k))) (8 - r)

theorem verifiedLayers7_intro (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ)
    (h : ∀ k, k < 8 - r → verifyStage (st r (k+1))
      (fun m b => bell (r+k) m b (certified st r k)) = true) :
    verifiedLayers7 st r = true := every_intro h

theorem certified_le7 (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r k m b : ℕ) (hk : k ≤ 8 - r)
    (h : verifiedLayers7 st r = true) :
    certified st r k m b ≤ envelope r k m b := by
  induction k generalizing m b with
  | zero => exact le_rfl
  | succ k ih =>
    have hrow := every_spec (p := fun k => _) (show every _ (8 - r) = true from h) (i := k) (by omega)
    exact (lookup_le hrow m b).trans (bell_mono _ _ _ fun i d => ih i d (by omega))

/-- Tighter lower bound on max(B) for B ⊆ A.erase N (|B| ≤ 7) when all elements of A.erase N
are at most b < N, using window width b and gap N - b at the top step. -/
theorem bound_on_subset_gap {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut bound : ℕ → ℕ} {N b : ℕ}
    (hbN : b < N)
    (hcut : ∀ r, 1 ≤ r → r ≤ 7 → cut r ≤ 512)
    (hv : ∀ r, 1 ≤ r → r ≤ 7 → verifiedLayers7 st r = true)
    (hcert : ∀ r, 1 ≤ r → r ≤ 7 → bound r ≤ bellGap 8 (N - b) (cut r) b (certified st r (8 - r)))
    {A B : Finset ℕ} (h : Erdos1.IsSumDistinctSet A N)
    (hc : A.card = 9) (hN : N ∈ A) (hle : ∀ y ∈ A.erase N, y ≤ b)
    (hB : B ⊆ A.erase N) (hne : B.Nonempty) (h7 : B.card ≤ 7) :
    bound B.card ≤ B.max' hne := by
  let U := A.erase N
  let r := B.card
  have hr : 1 ≤ r := card_pos.mpr hne
  have hr7 : r ≤ 7 := h7
  have hUA : U ⊆ A := erase_subset N A
  have hUcard : U.card = 8 := by rw [card_erase_of_mem hN, hc]
  have hNU : N ∉ U := notMem_erase N A
  have hUins : insert N U = A := insert_erase hN
  have hUsd : Erdos1.IsSumDistinctSet U b := by
    refine ⟨fun x hx => mem_Icc.mpr ⟨(mem_Icc.mp (h.1 (hUA hx))).1, hle x hx⟩, ?_⟩
    rintro ⟨S, hS⟩ ⟨T, hT⟩ heq
    apply Subtype.ext
    exact congrArg (Subtype.val : A.powerset → Finset ℕ) (@h.2 ⟨S, mem_powerset.mpr ((mem_powerset.mp hS).trans hUA)⟩
      ⟨T, mem_powerset.mpr ((mem_powerset.mp hT).trans hUA)⟩ heq)
  have hm : cut r ≤ 512 := hcut r hr hr7
  obtain ⟨t, ht⟩ := exists_rank h (m := cut r) (by rw [hc]; exact hm)
  let P' := U \ B
  have hdis : Disjoint P' B := disjoint_sdiff_self_left
  have hPB : P' ∪ B = U := sdiff_union_of_subset hB
  have hp : P'.card = 8 - r := by rw [card_sdiff_of_subset hB, hUcard]
  let w := B.max' hne
  have hwb : w ≤ b := hle _ (hB (max'_mem B hne))
  let i := rank U t
  let j := rank U (t - N)
  have ht_eq : cut r = i + j := by
    rw [← ht, ← hUins, rank_insert hNU t]
  have hji : j ≤ i := rank_mono U (by omega)
  have hi_le : i ≤ 2 ^ 8 := by simpa [hUcard] using rank_le U t
  have hwinA := window h t b
  rw [ht, ← hUins, rank_insert hNU (t + b)] at hwinA
  change rank U (t + b) + rank U (t + b - N) ≤ cut r + b at hwinA
  have g0 : i ≤ rank U (t + b) := rank_mono U (by omega)
  have g1 : j ≤ rank U (t + b - N) := rank_mono U (by omega)
  have h0 := growth U b hle (by omega) t
  have h1 := growth U b hle (by omega) (t - N)
  rw [hUcard] at h0 h1
  have eqShift : t - (N : ℤ) + (b : ℤ) = t + (b : ℤ) - (N : ℤ) := by ring
  rw [eqShift] at h1
  have hgap := window hUsd (t + b - N) (N - b)
  have eqGap : (t + (b : ℤ) - (N : ℤ)) + ((N - b : ℕ) : ℤ) = t := by omega
  rw [eqGap] at hgap
  let d := rank U (t + b) - i
  let d' := rank U (t + b - N) - j
  let L := expand 8 i - i
  let K := max ((i - j) - (N - b)) (expand 8 j - j)
  have hdlo : L ≤ d := by dsimp [L, d]; change expand 8 i ≤ rank U (t + b) at h0; omega
  have hd'lo : K ≤ d' := by
    dsimp [K, d']
    change expand 8 j ≤ rank U (t + b - N) at h1
    change i ≤ rank U (t + b - N) + (N - b) at hgap
    omega
  have hdd' : d + d' ≤ b := by dsimp [d, d']; omega
  have e0 := envelope_sound P' B hdis r w b rfl (by omega)
    (fun x hx => le_max' B x hx) hwb (fun x hx => hle x (mem_sdiff.mp hx).1)
    (by rw [hPB, hUcard]; decide) t d (by rw [hPB]; change rank U (t + b) ≤ i + d; dsimp [d]; omega)
  have e1 := envelope_sound P' B hdis r w b rfl (by omega)
    (fun x hx => le_max' B x hx) hwb (fun x hx => hle x (mem_sdiff.mp hx).1)
    (by rw [hPB, hUcard]; decide) (t - N) (b - d) (by
      rw [hPB, eqShift]; change rank U (t + b - N) ≤ j + (b - d); dsimp [d, d'] at *; omega)
  rw [hPB, hp] at e0 e1
  have eqShiftW : t - (N : ℤ) + (w : ℤ) = t + (w : ℤ) - (N : ℤ) := by ring
  rw [eqShiftW] at e1
  have hwinW := window h t w
  rw [ht, ← hUins, rank_insert hNU (t + w)] at hwinW
  have hsum_env : envelope r (8 - r) i d + envelope r (8 - r) j (b - d) ≤ w := by
    change envelope r (8 - r) i d + i ≤ rank U (t + w) at e0
    change envelope r (8 - r) j (b - d) + j ≤ rank U (t + w - N) at e1
    change rank U (t + w) + rank U (t + w - N) ≤ cut r + w at hwinW
    omega
  have hbell_le : bellGap 8 (N - b) (cut r) b (envelope r (8 - r)) ≤ w := by
    unfold bellGap
    refine Nat.le_trans (minFrom_le _ _ _ j (by omega) (by omega)) ?_
    dsimp only
    have hsub : cut r - j = i := by omega
    rw [hsub]
    change (if L + K ≤ b then minFrom _ L (b - K + 1 - L) else 512) ≤ w
    rw [if_pos (by omega)]
    exact Nat.le_trans (minFrom_le _ _ _ d hdlo (by omega)) hsum_env
  have hcert_r := hcert r hr hr7
  have hmono := bellGap_mono 8 (N - b) (cut r) b (fun ii dd => certified_le7 st r (8 - r) ii dd le_rfl (hv r hr hr7))
  exact (hcert_r.trans hmono).trans hbell_le

/-- Certified lower bound on the second-largest element of any 9-element sum-distinct set
with exact maximum N ≤ 160, using a single bell step (no stage table needed for r = 8). -/
theorem second_largest_of_bell {N lo8 cut8 : ℕ} (hcut8 : cut8 ≤ 512)
    (hbell8 : lo8 ≤ bell 8 cut8 N (fun i _ => expand 8 i - i))
    (A : Finset ℕ) (hA : A ⊆ Icc 1 N) (hN : N ∈ A) (hcard : A.card = 9)
    (hno : ¬ ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id) :
    ∃ b, lo8 ≤ b ∧ b < N ∧ b ∈ A ∧ ∀ y ∈ A.erase N, y ≤ b := by
  have hsd : Erdos1.IsSumDistinctSet A N := by
    refine ⟨hA, ?_⟩
    rintro ⟨S, hS⟩ ⟨T, hT⟩ heq
    apply Subtype.ext
    by_contra hne
    exact hno ⟨S, mem_powerset.mp hS, T, mem_powerset.mp hT, hne, heq⟩
  let U := A.erase N
  have hc8 : U.card = 8 := by rw [card_erase_of_mem hN, hcard]
  have hne : U.Nonempty := card_pos.mp (by omega)
  obtain ⟨t, ht⟩ := exists_rank hsd (m := cut8) (by rw [hcard]; exact hcut8)
  let w := U.max' hne
  have hwm : w ∈ U := max'_mem U hne
  have hwA : w ∈ A := mem_of_mem_erase hwm
  have hw_lt : w < N := lt_of_le_of_ne (mem_Icc.mp (hA hwA)).2 (mem_erase.mp hwm).1
  have hP : ({N} : Finset ℕ) ∪ U = A := by rw [singleton_union, insert_erase hN]
  have hdis : Disjoint ({N} : Finset ℕ) U := disjoint_singleton_left.mpr (notMem_erase N A)
  have hh := envelope_sound {N} U hdis 8 w N hc8 le_rfl
    (fun x hx => le_max' U x hx) (le_of_lt hw_lt)
    (fun x hx => by rw [mem_singleton.mp hx]) (by rw [hP, hcard]) t N
    (by rw [hP]; exact window hsd t N)
  rw [hP, card_singleton, ht] at hh
  have hwinW := window hsd t w
  rw [ht] at hwinW
  have hlo : lo8 ≤ w := by
    have heq : envelope 8 1 cut8 N = bell 8 cut8 N (fun i _ => expand 8 i - i) := rfl
    rw [heq] at hh
    omega
  exact ⟨w, hlo, hw_lt, hwA, fun y hy => le_max' U y hy⟩

/-- Directly turn a fixed-b slice refutation into a collision, using gap-certified bounds sb. -/
theorem slice_gap {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut sb : ℕ → ℕ} {N b : ℕ}
    (hN160 : N ≤ 160) (hbN : b < N)
    (hcut : ∀ r, 1 ≤ r → r ≤ 7 → cut r ≤ 512)
    (hv : ∀ r, 1 ≤ r → r ≤ 7 → verifiedLayers7 st r = true)
    (hcert : ∀ r, 1 ≤ r → r ≤ 7 → sb r ≤ bellGap 8 (N - b) (cut r) b (certified st r (8 - r)))
    (hsbN : ∀ r, 1 ≤ r → r ≤ 8 → sb r ≤ N)
    (hsb8 : sb 8 ≤ b)
    (hrej : ∀ A : Finset ℕ, Ctx A N sb →
      ¬ St A 7 b (fcommon (fcommon F0 (Nat.pow 2 N)) (Nat.pow 2 b)))
    (A : Finset ℕ) (hA : A ⊆ Icc 1 N) (hN : N ∈ A) (hbA : b ∈ A)
    (hle : ∀ y ∈ A.erase N, y ≤ b) (hcard : A.card = 9) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  have hsd : Erdos1.IsSumDistinctSet A N := by
    refine ⟨hA, ?_⟩
    rintro ⟨S, hS⟩ ⟨T, hT⟩ heq
    apply Subtype.ext
    by_contra hne
    exact hno ⟨S, mem_powerset.mp hS, T, mem_powerset.mp hT, hne, heq⟩
  have hbound : ∀ (B : Finset ℕ), B ⊆ A → ∀ hne : B.Nonempty, B.card ≤ 8 →
      sb B.card ≤ B.max' hne := by
    intro B hB hne hB8
    by_cases hNB : N ∈ B
    · exact (hsbN B.card (card_pos.mpr hne) hB8).trans (le_max' B N hNB)
    · have hBU : B ⊆ A.erase N := fun x hx =>
        mem_erase.mpr ⟨fun e => hNB (e ▸ hx), hB hx⟩
      by_cases h7 : B.card ≤ 7
      · exact bound_on_subset_gap hbN hcut hv hcert hsd hcard hN hle hBU hne h7
      · have hB8eq : B.card = 8 := by omega
        have hUcard : (A.erase N).card = 8 := by rw [card_erase_of_mem hN, hcard]
        have hBeq : B = A.erase N := eq_of_subset_of_card_le hBU (by omega)
        have hbB : b ∈ B := by rw [hBeq]; exact mem_erase.mpr ⟨by omega, hbA⟩
        rw [hB8eq]
        exact hsb8.trans (le_max' B b hbB)
  have c : Ctx A N sb := ⟨hsd, hcard, hN160, hbound⟩
  have hb_er : b ∈ A.erase N := mem_erase.mpr ⟨by omega, hbA⟩
  have hbN_ne : b ∉ ({N} : Finset ℕ) := fun hx => by have := mem_singleton.mp hx; omega
  have hst : St A 7 b (fcommon (fcommon F0 (Nat.pow 2 N)) (Nat.pow 2 b)) := by
    refine ⟨(A.erase N).erase b, insert b {N}, ?_,
      (erase_subset _ _).trans (erase_subset _ _),
      insert_subset_iff.mpr ⟨hbA, singleton_subset_iff.mpr hN⟩, ?_,
      free_insert (free_insert free_empty (notMem_empty _)) hbN_ne, ?_⟩
    · rw [card_erase_of_mem hb_er, card_erase_of_mem hN, hcard]
    · refine disjoint_left.mpr fun x hx hp => ?_
      rcases mem_insert.mp hp with e | hp
      · exact (mem_erase.mp hx).1 e
      · exact (mem_erase.mp (mem_of_mem_erase hx)).1 (mem_singleton.mp hp)
    · intro x hx
      have hne_b : x ≠ b := (mem_erase.mp hx).1
      have hx_le := hle x (mem_of_mem_erase hx)
      omega
  exact hrej A c hst


namespace St0

def stages : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 2,1 => (1,8,145,0x40404041004000000000000000000020204040404040e04000000000000000101020202020202020903000000000000000000000000000000018081c040404040404040404040404040404044410000000000002020202020204040404041608000000000000010102020202020202020a03)
  | 2,2 => (1,16,145,0x40404041004000000000000000000000000000404040604000000000000000000000000000102020303000000000000000000000000000000000000000000000000000000000000004040410101000000000000000000000000004040404080a000000000000000000000000010202030406000000000000000000000000000001820103000000000000000000000000404040410141c00000000000000000202040404040408100e000000000001010202020202020202050b06000000000000000000000000000000018083c04040404040404040404040404040404441c00000000000202020202020404040404160c000000000000010102020202020202020a04)
  | 2,3 => (1,32,145,0x4040400000000000000000000000000000004020400000000000000000000000000000002010300000000000000000000000000000000000000000000000000000000000000000000404140000000000000000000000000000040a040a0000000000000000000000000001020303060000000000000000000000000000000200838000000000000000000000000000404100c200000000000000000000000040404040c0a10000000000000000000000001010203060509000000000000000000000000000001820105000000000000000000000000004041018102800000000000000000000000000020408061600000000000000000000000001020202040b00000000000000000000000000000304810500000000000000000000000000404101c102c0000000000000000000000020204040a0a1800000000000000000000010102030303060c000000000000000000000000000181020186800000000000000000000000404041014143400000000000000000000020204040a0c0c1800000000000000000000000101020306050d0000000000000000000000000001818301868000000000000000000040404041010181c300000000000020204040404040808080e1614000000000001010200020101010202050b0b000000000000000000000000000000018085c040404040404040404040404040404044428000000000002020202020202020204041610000000000000000000000102020202020605)
  | 2,4 => (1,58,145,0x2010600000000000000000000000000000002008380000000000000000000000000000041408200000000000000000000000000000040a041200000000000000000000000000000203020a000000000000000000000000000002040105000000000000000000000000000001020082c0000000000000000000000000000040c041800000000000000000000000000000105020d000000000000000000000000000001840106800000000000000000000000000000418083800000000000000000000000000000208041e00000000000000000000000000000102020f00000000000000000000000000000000000000000000000000000000000000000041c0840000000000000000000000000040a161c081e0000000000000000000000000203080c04100000000000000000000000000002038501888000000000000000000000000000c14200c4800000000000000000000000000040a0c062400000000000000000000000000000307021300000000000000000000000000000183810a00000000000000000000000000000142408500000000000000000000000000000040c042a00000000000000000000000000020609031500000000000000000000000002038406020a0000000000000000000000404101420301854000000000000000000020204040a0a120e2c0000000000000000010102030303070c081600000000000000000000000081020385028b800000000000000000004040410101c201c5c000000000000000002020404080c1418102c0000000000000000000001010305080a061700000000000000000000000081028284028b8000000000000000000040408101818181c58000000000000000002020408080e1a20102800000000000000000001010202050b0e071500000000000000000000000000000304810b000000000000000000000000404101c28145800000000000000000000000002040a10082e00000000000000000000000001030306041700000000000000000000008081820202030b00000000000000000000404040404080c1c5c0000000000000000000000020202020a0a2e00000000000000000000000001020306041600000000000000000000000081820384028a000000000000000000000000404101420145400000000000000000000000204080a100a2a00000000000000000000000102050508051400000000000000000000018181830304030900000000000040404040c1010181818242c3c0000000000000002020204040608080e1220000000000000000000000001010202050510000000000000000000000000000000018087c000000000000000000000004000004044434000000000000000000000000000002040414000000000000000000000100020202020606)
  | 2,5 => (8,89,105,0x9011e0000000000000000028486818f00000000000000008142430107c00000000000004060e14160a3e00000000000307080b1014061e0000000000000203840789828f80000000000000814183444148000000000000000060e161e084200000000000000070b0f120421000000000000000204060882110000000000000000018283c0c8c000000000000000010141c0646000000000000000000080c02240000000000000000038507019200000000000000020283c4c108c00000000000000001018240648000000000000000002080c0325000000000000000002040701928000000000000000000103008980000000000000000000a14044c00000000000000000407080325000000000000000000028301130000000000000000000101c089800000000000000000a1c28064a0000000000000b1215191905230000000000000386898c0c829200000000000001428384c5c1494000000000000000e14222a084c00000000000007080a12160526000000000000000404050a02138000000000000000410203c10a0000000000000000414102008500000000000000000020609032900000000000000000003840114800000000000000001824280ca00000000000000000000e1204520000000000000000000007012a000000000000000000000400950000000000000000000002404ac000000000000000000001002560000000000000000000a0e022a0000000000000000000386011580000000000000000000c2408ac00000000000000060e16200854000000000306080c0f10140728000000000082040606880a03948000000000008142430344418a80000000002040c12141c280e540000000000000407080c11052b0000000000020283848507031580000000810141c202c3c5020a80000000002060c0c0c141e0e560000010103040404080c10092b80808080808183848505860615404040414181c282c303c4c30a000000202040c0c0e141820125200000001010206080b0b1008290000008081030304058587049440404040818181820302c30309a0202040c0c0e141a2028321846000001010206080b0b0e13092400000000008103030485888392800000000041010181c34441c9400000000020202020a0c140e4c00000000000000000006070226000000000000008082828482928000000000000000000041008980000000000000000000408044c0000000000000000010105032500000000000000000001028111800000000000000000000040490000000000000000000000202480000000000000000000000000000000000000000000000028090800000000000000001424280c780000000000000000000a12043e0000000000000000000508021f0000000000000002028385020f000000000000000101c1c281070000000000000040a0a0a0c0a360000000000000000030303031d)
  | 2,6 => (44,131,84,0x19014900000000013171919044800f13171819191919084690d10141718191919094790c0d111415191919094870a0b0f1213191919094980a0e1012161919190949000000f1014191919064a00000000e11121919054b00000000f10141919054b0000000000e111819044c0000000000c131719044c00000001115191919054b00000000f13171919054c00000000012161919044d00000000014181919044d00000000000001618024e00000000000000018014e00000000000000018014d00000000000000000000000000000000000018014e00000000000000000000000000000000000018014b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018014e00000000000000000000000000000000000014014b00000000000000000000000000000000000013014c00000000000000017014b00000000000191919034900000191919191919064600000001919191919054700000001919191919054800000001819191919054900000001819191919054900000000000191919034a00000000000181819034b00000000000000019014b00000000000000018014c00000000000000000000000000000000000019014b00000000000000019014c00000000000000018014d00000000000000018014d00000000000000000000000000000000000001014e00000000000000005014d00000000000000000000000000000000000004014e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000219024900000000004191919044600000000002061919044700000000001050919044800000000003071819044800000000001050c19044900000000000070a18034900000000408091819054800000000006070a180449000000000040809180449000000206080a0e1006480000506090d0e11190747000000304070b0c1006490000000000104080b044b00000000000000206024d00000000000000001014f)
  | 3,1 => (1,16,138,0x101010104010000000000000000000000004040808100800000000000000000000010202030305030000000000000000000000c0c0c0c0c1410000000000000000000030404040404060400000000000000000080c10101010141c140000000000000000030303030303050706000000000000000000000000000101808180000000000010101010101010101050a070000000080808080808080808080818301e0202020202020202020303030306061006c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c401c0000000000040404040404040404040a07000000c0c0c1010101010101010101034180000020203030303030303030303030d04)
  | 3,2 => (1,32,138,0x101020100000000000000000000000000008080808000000000000000000000000020303030300000000000000000000000080c0c0c1010000000000000000000000004040404040500000000000000000000c0c0c101014181400000000000000000000000003030603060000000000000000000000000000018041c000000000000000000000101010105050800000000000000000000000080808201020000000000000000000000000030307030900000000000000000000000040c10101028000000000000000000000204040509050a0000000000000000000001010141418142c000000000000000000000005060609040b00000000000000000001014181828281828000000000000000000010506070707060b00000000000000000000808181c1c201830000000000000000002030306060809070c00000000000000000080c0c0c0c1c241c34000000000000000004040404040709070d00000000000080c10101010101020282830000000000000030303030303030509090d00000000000000000000000001010200c340000000101010000010101010505080c0c00804000000000408080808181824243c2a020000000000010002030303030606100bc0000000000040c0c0c0c0c0c0c0c0c402c0000000000040300020403040404040a0a000000c00000004081010101010101034200000020203030303030303030303030d05)
  | 3,3 => (1,63,106,0x804080000000000000000000303020300000000000000000000c0c081000000000000000000002040205000000000000000000810100c18000000000000000003030603060000000000000000000001c041c000000000000000000010702080000000000000000000081808240000000000000000000203020a0000000000000000000102808280000000000000000000409020b00000000000000000000c1808300000000000000000000007010d000000000000000001818300c340000000000000000030709030e00000000000000000081c200c3c000000000000000206080b040f0000000000000000c101c2410400000000000000004060a0e0410000000000001418282c383c183c00000000000606090b0b0c0610000000000000c18182828341844000000000105060707070d071200000000008181c1c20303c1c48000000000303060608090f07130000000080c0c0c0c1824342050000000040204040407090f081400000000c000c0c101010282054000000000000010303090d05150000000000000001828304810500000000000010105070b110615000000000000004081818301458000000000001030303090f061600000000000000010102030105c000000000000010405080905170000000000008101818344018580000000000040606070b0d06170000000040c141c1c20282c205c0000000204040608090e1108160000008101c24303c3c484c2450000000010409090c0c0f100815000000000001c202424303418580000000001040709090a0a07160000000000010102028282c185c0000000003060509090b0c071700000000c1418182428303420580000000002070707070b0d071700000000818181c1c1c2c34205c0000030305060608080b0d09168080c0c0c181c20202030383050000204040404070707090d0a150080c1010101010101820302c54020303030303030307070b0b140000000000010101018202418480000010105050509090b0c090f000000000040808181818241c4000000000020303030306060710000040c0c0000000c080c0c283c0000000000000303030404050d0000000041010101010101020280000020000030203030303090a)
  | 3,4 => (11,101,106,0x3c400858000000000000070e0f1114051500000000000182428383c481858000000000606090b0b0c1307170000000000c14182828344c1c600000000002020507070d12071900000000008101820303c581c640000000000020608090f16061a00000000000000c18243450146c0000000000000204070910051c00000000000040810102c5818700000000000000003030a11041d00000000000000000001c4008780000000000000001070d13041e00000000000000004183040107c0000000000000103090d0f051f000000000000c20283858701878000000000000030709151b051f0000000000000001018405810800000000000000000040c130321000000000000000001c48600c840000000000000000020a15032200000000000000000000840088c000000000000000000030f02230000000000000000000003004900000000000000000000d110224000000000000000004048600c8c00000000000000000310170324000000000000000001040480c9400000000000000010e1012042500000000000000000003c40089800000000000000001010120326000000000000000404050581094000000000000001010171404260000000000000003840486010980000000000070f1215191e062500000083440486074788488248c000001030e1016191b1e1f092400000000010384058606c701c94000000000309101314161907260000000002440404c5454581c9800000000060d101014141707270000000001430403c44445c1ca000000000070f111012151907280000000000c1c2c34404c5c1ca40000000107080c1011131908290000410203034384854647028a0000003090b0c0e0e14161c0929000000c1c2028343448586824a800040507090a0a1014161c0a2a00004081820282c3840445c28ac00010309080b0b0e1014180a2b004101824282c34445058702ca800070707070a0c0c0f11170a2b818181c1c1c282c3030304830ac000406080809090b0f15190a2a008101820203038506068802ca00000020407090d1315191d092900000000c1018203848506820a8000000000303090d0f151d072a0000000000000102830405014ac00000000000307090d0d13062b0000000000c1824242c50681ca80000000000030606070b12062b0000000000000001024344010ac000000000000090b0d0f10052a00000000024242c343c444c1ca000000000000709090b10120629000000000000000203c404810a40000000007090d0f0f0f0f072801c2424242424242c4058602c980000000b0f1016181a1c1d082300000002c2c34405058607020900000000009090d101215180725000000000003c343844505818940000000000000a0b0e0f11052600000000000002c2c303c401498000000000007090b090b0d062500000000000001c2424343414980000000000000007090b0d042600000000000001030343c3c149400000000070a0a0c0d10110723000000000001c24242c3c4018900000000000090a0b0b0f100624000000000102424242c3c401c8c00000507090a09090b0f0f092140c0c18181c242c30302c24307c00000001050607080a0b090821000000000000808181c1c1c188c00000000000000020204030425)
  | 3,5 => (59,155,101,0x16009f8000000000000000008ca809000000000000000003a3e4c068200000000000191a1e252c05410000000000b8c0c8d109403210000004c505460648098ac210a020262a2a2c3a46505658168200e101414171d22252b2c0a420000788888b8d8f92949604a18000004048545c748894b021100000020242a323a404e58108800000001012181a1f262c0745000000000088a8c8e1195032300000000005058688094b0191800000000024282a3642500c8e0000000001214181c1f2606470000000088a8c0d10139603a30000000000004c546c88b0151c00000000000001c202e440890000000000000d0f151c230548000000000000000090c9001a480000000000000005470940d24000000000001c2a3c4c580a900000000000000141b2127044900000000000078c0f121402a480000000284c6c748c9ca41d20000002c38444850585858108c0000000171d2123292c2c0747000000000000e0f13161602a4000000000000006c8cacb011240000000000000004c5858069200000000000000000292c024a00000000000000000001400a580000000000000000000a4052c00000000000000000000000000000000000000000000000000000000000000000001616012580000000000000000000a805300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054029600000000000000000002a014c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001500a580000000000000000000a805300000000000000000000540298000000000000000002c2c024b0000000000000151616160224800000a8b0b0b0b0b0b0b021180000000545858585858580e8e0000000012a2c2c2c2c2c07480000000000116161616160324800000000004b0b0b0b0b019240000000000008545858580a940000000000000070f2a2c044b00000000000020607151602a5800000000000041c24344c153000000000000040c101c280a9800000000103070d0f1720074b00000000000010306090d82a6000000000000000c243c581134000000000000008182a38089a000000000000000050e15034e00000000000000005088c01a70000000000001c38546c741534000000000000010263438089c0000000000000080f1517044e000000000018508090a8c8326800000102c38485860a8b0212c000000004121e2a2e30580e98000000000050a1014162a064d0000000000387088a8c9603268000000000102c404860681938000000006141a222a30340e9c0000005080d1315181a2c084d0000000828587898c8d8d84270000001420344c5860687021380040e1a282c2e2e343838149a00000040a111315171819084f000000001048809098a0a83a8800000000000143040484c154c000000000000008161a1e08aa0000000000000000007090257)
  | 4,1 => (1,32,203,0x40408040000000000000000000000000000000000000000000101010100000000000000000000000000000000000000000000303020300000000000000000000000000000000000000000020608060800000000000000000000000000000000000000000001010081400000000000000000000000000000000000000020282828202800000000000000000000000000000000000103040506060606000000000000000000000000000000000000608080c0c0e0c0e000000000000000000000000000000000101010141c1c1c1c2000000000000000000000000000038102028303838384040504000000000000000000000000000000003040606060608090809000000000000000000000000000000000040a0c0e0e0e120e1400000000000000000000000000000000c0c18181c20202820280000000000000000000000000000000000018283040484830580000000000000000000000000000000000040407090a0a060b000000000000000000000000000000000000a10141414140c14000000000000000000000000000000000040418242c2c2c1c2c00000000000000000000000000000000008101038405858386000000000000000000000000000000000030303070a0a0c070c000000000000000000000000000000000080804060e0e160e1a000000000000000000000000000000000080c10101020301c340000000000000000000000000080008102020282850606058600000000000000000000000000000020204050606060a0a090d00000000000000000000000000000080c0c0c0c0c0c0c16121a00000000000000000000000001c1c1c1c1c1c1c1c1c2c2c2c3000000000000000000202038383838383838383838505050785000000000000000000405050506060606060606060606060f0b00000000000000a0a0a0c0e0e0e0e0e0e0e0e0e0e0e0e0e221600000000808080c181c1c14141414141c1c1c1c1c1c1c1c502800000001820283018282828280828282830303030303030a04400000300030000000000030304030404040404040404041805)
  | 4,2 => (1,60,170,0x40105000000000000000000000000000000000000014041800000000000000000000000000000000040506030600000000000000000000000000000000c10181c101c000000000000000000000000000002030507080508000000000000000000000000000000010181c20102400000000000000000000000000000004050609040a000000000000000000000000000000c181c242814280000000000000000000000000000000607080b040b00000000000000000000000000000001018242c10300000000000000000000000000000000104090a040d000000000000000000000000000000000202c340c3400000000000000000000000000000001060a0c040e000000000000000000000000000000004082434103c00000000000000000000000000000003080d0e040f00000000000000000000000000000000c1028381040000000000000000000000000000005050a0e0e051000000000000000000000000040418182c3c3c3c203c000000000000000000000000000205080c0f100610000000000000000000000000000000814243c40144400000000000000000000000000000005060c0f041200000000000000000000000000000101824304814480000000000000000000000000000040708091105130000000000000000000000000000014182028381450000000000000000000000000000207090a0b130614000000000000000000000000000001c282c30441454000000000000000000000000000a090c0c0d1306150000000000000000000001c24283030344450502450000000000000000000000a0a0a0b0d0d0d1212091500000000000000000001c20282c30303434383828580000000000000000030409070c0c0c0c0e0f140b1600000000000000000000008102c2c3034343c40245c00000000000000000000040807090b0d0e10140917000000000000000000c141424282c3838404c542c5800000000000000000001050a090d0c0d0f0f110a170000000000000000000140c040030283438404c285c000000000000000000000005070c0d0f0f141408160000000000000000000041c28283c40405050502850000000000000000000000003050b0d101010100815000000000000000000000000010182c3c4444441c5800000000000000000000000305080d0e11111208160000000000000000000000000101824343840481c5c000000000000000000000003020807090d1112081700000000000000000000000000c14243444444c1c58000000000000000000000000000004060a0d120517000000000000000000000000000100c1c243444185c00000000000000000000000000040707090e120616000000000000000000000001c101c282c4048482050000000000000000000000004030407090c1010081500000000000000000000004081010142428303824540000000000000000020204050606060a0a0a0f0b1400000000000000010181814181818182c2c3c3c3048000000000704060707070707070a0b0b0e0e0e0f0f00000000010101c1c141c1c1c1c1c1c1c2828283c40000000000405040205060505010406060606060f1000000140800001c000000000000081c1c1c1c1c443e00000000000000000000000003070706070506140d0000000000000000000141014000000140c18182828000000000000000000000000000003040404040507)
  | 4,3 => (8,92,108,0x12011c0000000000000000012131b031c00000000000000010121319041d00000000000000f10111315051e000000000060c0f1214151b071e00000000003080c10131519071f0000000000809111314151d071f00002050a0e1213151b1d1e0a1e0000005090b0e1214171b1c091f000000105070b1114151718092000000000105090e1315161908210000000050a0e121417191f0821000000000000b0f1217181b06220000000000000090d15181b05230000000000000001216191f04230000000000000000814181b04240000000000000000f151a1d042400000000000001115192022052300000000000000c11181c1e052400000000000000010171b1d042500000000000000013191c1f04250000000000000000d12171b04260000000000000030d121b21052600000000002050e171c2122072500000000003040612171d1e072600000000003050c14181e220726000000004061314191e222208250000f1015151a1a1e2323230a230000b0c111116161b1f1f1f0a2400000080d0e1215181c1f20092500000000507080910151a1f082600000020607090d11121f2209260000000020307090d1012220827000000000000305090c0e1f0628000000000000004080a1c21052800000000000000104090e210529000000000000000060a0e1f04290000000000002070a101f250628000000000000004090c1c220529000000000000000070a0d1f042a0000000000000070a0b1221052a000000000000004090b1116052b0000000000000090c0d141c052b0000000000a0b0d10141c25072a000000000070a0c0e10161c072b000000004060b0d0f141c21082b0000104070d0e10161d1f250a2a0050a0d1014191d1f2326260b28000070d0f1116171d1f24240a29000040d0f111213191d1e200a2a0000a0f11121317191a1e200a2a000070f1011121317171a1c0a2b004100f10111313131718180b2bd0e10111212131314141e230c2a000090b0f11121214151a1f0a2b001070c001012131516191b0b2b70000000013141416171f210c2a0000000141517181a1f2224082800000000000151718181c2006290000000000000151718181c052900000000000000915181e210528000000000151718181d222207260000e1518181d1e1e2222220a230000a0b101018191a1e1e1e0a2400000070c0c1114161a1a1a0925000000000080d1316161616072500000000000000f0d0e171705260000000000000000e131718042600000000000090e1518181806250000000000000090d15171805260000000000000000503171804260000000000000000002151703250000000000000000005171803230000000000000000000030f022400000000000000000000017012400000000000000000000008012300000000000000000010b18032100000000000070409151818061e000000000000000080d1115041f000000000000001090d1011051f0000000000005070c0d0e11061e00000010508090a0d0e0e07091c000000000000606060a0a06061e000000000000000000406040320)
  | 4,4 => (48,134,102,0xc8d0092400000000000292e323a40054800000000009094a8b0d0e8192400000222324262832383c0849007c889098a0b8d0e0ed0c2922325272c3234393b4143440b46009098a0b8c8cce4f50508291c02223282c2e2f353b3c3e0a4800008098a0acb0ccdce0f0252401c242627282f3435383c0a490070849498a0b0c0c4d4e0292800000000026282c2f3134064b00000000000000acb4bcc0112c000000000000000002b2c024c000000000000000000b4dc093000000000000002d333c42044b00000000000000000000f80530000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc05340000000000000393d4446044b000000000000000000010805300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010c05340000000000000393e4344044b000000000000000000fd000930000000000000000003b3c024c00000000000000d8e10110112c00000000034363b404444064900c4c8dcdcf0f101151514291802d2e333338383c4141410a470000a8bcbcd0d0e0f4f4f425200000c0d0d1115161a1b1f094900202424344448585c6c7029240040505090d0e121317180a4a0000000000141824384c54192c000000000000005091113044b0000000000000000003438093000000000000000000090a024c0000000000000014182c40112c000000000000000000006014c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007014d000000000000000c143040112c00000000000000000000a014c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b014d000000000000001c345870112c00000000000000000121c024c000000000000000000747809300000000000000191a1c1e044b000000000054606874848c19240111418191d212324282d0a4600344450546884888c94b4291c0000d1112161d1e2123290948002c343850686c7484989c2920007080c1016171b2123250a491418203840545c748890982d240060e11151b212325272a0a4800000034445c848c94989c212400000000f151d1f242526074a0000000000243c5c6c80841930000000000000000151718034e)
  | 5,1 => (1,63,193,0x20204000000000000000000000000000000000000000002030203000000000000000000000000000000000000000001820102000000000000000000000000000000000000000000c14081400000000000000000000000000000000000000000a0a040c000000000000000000000000000000000000000506060306000000000000000000000000000000000000010383038203800000000000000000000000000000000000408101c201420000000000000000000000000000000000000060a1012081200000000000000000000000000000000000002050909040a00000000000000000000000000000000018304850505030500000000000000000000000000000000004181c282c2c182c00000000000000000000000000000000000a0e1216180a1800000000000000000000000000000000000307080a0c050d000000000000000000000000000000000003040506868286800000000000000000000000000000000001418282c3814380000000000000000000000000000000000060c0e161c0a1e0000000000000000000000000000000000050a0d0d0f050f00000000000000000000000000000000000182048607028800000000000000000000000000000000000101c3c3c3c1440000000000000000000000000000002021e1e1e1e1e1e101e000000000000000000000000000000000e101010101006100000000000000000000000000000000004858788080883088000000000000000000000000000000000034383c44441448000000000000000000000000000000001c20202424240c2400000000000000000000000000000000100e0f101213061300000000000000000000000000000000048587080889830a00000000000000000000000000000002c2c40444848501c50000000000000000000000000000016161a2022242626102a000000000000000000000000000c0e0f0f101113141409150000000000000000000003050687078787890a0a0a0a060a000000000000000000404041c2c343c4040404c545454385400000000000000000000020410161620202222282a2a182c000000000000000000000303060a0e0f1012121414160c160000000000000000000002020205068688090909090a860b800000000000000000c1014141428283844484c4c4c58385c000000000000060608000a0a0a161e22262628282c2c202c00000000000000030000050504060c0f1212141314140f17000000000000000000000383828386868809098a8a8a860b8000000000000000000001c20202c34444c5454545454305800000000000000000000040c1c2026262828282828281828000000000000000000010306070e12121415151515150d1500000000000000000000000102830707898a0a8a8a8a858b000000000000000000000000c141820384c4c505050582c580000000000000000000000000c0816161c1e2424242a142e0000000000000000000000000000020b0b0d0f0f13160817000000000000000000000000000404050505070a0b0b048b000000000000000000000000000081420242c2c444c50245c000000000000000000000000000c0c0e14141622202a122e000000000000000000000002020507090a0a0c1215150b16000000000000000000000102840485058608090a0a0a060a0000000000000000000000018202024282c34344444442c5400000000000000000000080a12121616181818181824182a000000000000000000050a07090a0c0c0d0d0d0d12120d14000000000000000283048505850586868686868888888789000000000141c2428242c30303030303030303c3c3c3c483c00000000000e1010101414141414141414141414141422200000000008060b0b0b0b0b0b09090b0a0b0b0b0b0b0b1210000002020205858585038383848484858585858585858a07c04000808181c040814081024242828282828242828285c34040400000000000000101010100e0c000c0e101010102c14000000000000000000000000000003030505030404020806)
  | 5,2 => (6,97,148,0x17011800000000000000000000000000000171802190000000000000000000000000141618190419000000000000000000000000e1416171a051a000000000000000000000090e1517181a061b000000000000000000007080d14171819071c00000000000000005060a0e1416171a1c091c0000000000000030406080f1415151a1b0a1d0000000000000000305060d121516191c091e00000000000000304090a0f1416171c1d0a1e0000000000000000004070a1213181b1d081f0000000000000000006090f1315191d1d081f00000000000000a0a1010171a1d1e1e1e0a1e000000000000005070b0b151a1b1e1f1f0a1f00000000000000204080912191b1d1f1f0a2000000000000000000070a0d171b1b1e1e082100000000000000000000a141a1c1c1c2107210000000000000000000070f151a1c1d2007220000000000000000000000c12151b1d1e062300000000000000000000709121a1c1e220723000000000000000000005080b12141f2007240000000000000000000090a0f11161d2207240000000000000000607090f141e20222309230000000000000000102071013161e202109240000000000000000001080c12131a1b2208250000000000000000203091011151f1b1f09250000000000000000103040e101216181c092600000000000000002040b101111161c220926000000000000000060e0f11141f22222409250000000000000000000040d12131e212307260000000000000000000010413141c1e22072600000000000000000010714181a23232308250000000000000060f15152323232323230a230000000000000060c10102224242424240a24000000000000007070d0d1d1f232424240a2500000000000000000080812171e232323082600000000000000102040f161c212121260a2600000000000000000020414181c1c1c25082700000000000000000000511171919192307280000000000000000002030e17181a1d270828000000000000000000005060a16191b2507290000000000000000004050914161a2223082900000000000000205080c14191b2325270a2800000000000000106070c15181a2223250a2900000000000000004060d111718191d22092a00000000000000307080e15161a1c1e240a2a00000000000000306080913151a1b1d210a2b0000000000004050709101a1a1a1c1e260b2b0000000000005060b13141b1b1e2327290b2a000000000000005070a10171b1e2024260a2b0000000000005060b0f131b1d1f1f21270b2b00000000006090c12191d1e1e202428280c2a00007080d11191c1d1e1f1f24252828280f2800006080b111a1b1b1c1d1f20202525250f2900000090b1216191a1b1b1b1e202020200e2a000080c0d131719191c1c1c1f212121270f2a000080b0d0e141712181c1c1d1f2121220f2b0090a0c0e0f000110161c1d1e20202227102ba0b0000000010131c1c1e1e1e21222628112ab000000000f0f1115151c1d1f1f212123112b0000000000f11131a1a1b1e1e1f1f22260c2b000000000101616191b1c1e1d1e2124270c2a0000000001616161c1c1c1f1f222527270c28000000000001111171b1d1d1d202022220b290000000000f0000151b1d1d1d1d2020230c29000000000001014161c1c1d1d1d1e24240b280000000001117171a1c1d1f1f1f2424240c2600000000000111d1f1f1f1f1f232323230b230000000000000001a1d1d1e1e1e1e1e1e0924000000000000000051c1c1d1f1f1f1f1f0925000000000000000020a1d1d1f1f1f1f2009250000000000000000005091d1d1e1e1e200826000000000000000020808081c1c1c1f200926000000000000003030303070e1d1f1f210a250000000000000000000000405051c1d1d0626000000000000000000000050506091c1d062600000000000000000060606070a0d1d1d08250000000000001010107070b11111c1f200b23000000000000000000202070c0c101c1d0824000000000000000000003070707070b1c072400000000000000000020202020606071d08230000000000000000000020305071a1d1d072100000000000000004060a0c0d141c1c1c091e0000000000000000305090a0b11151617091f0000000000000000008090a0d12131315081f0000000000000030709090d0d0d0e0f110a1e0000000000606060a090b0b0c0e1015160c1c0000101010606080907090d10110d0c0d0f1a00000000000010207030608090d0c08030b1c000000000000000000303040507080701081e0000000000000000000000404040403030621)
  | 5,3 => (44,140,102,0xe900091c0000000000037393d434505460000000000ccd8dce10108191c00000002b2f3536373b3d074800009498b0ccd0d8e8f1082520021242627313335393b3f0a49888c949cb8ccd0d0e4e9102d2400029313234373a3f444509480000000000c0d4d8f1050819240000000000036373c3d4505490000000000dcecf505151419200003238383d424246464609460000bccccce4f4f50d0d0c251c02a2a3030373a3d3e3e3e0a48000000acacd4e8ecf8fcfc2124000000032393b3d3f3f4607490000000000dcececf8f9041928000000000343a3c3c3c41064b000000000000e8ecf50118152c0000000000000393c3e41044c000000000000dce4f501101530000000000343b3e3f4449064b0000000000bcd4f4f4fd1019300000000002d303b3b3e43064d0000000000000000e8fd180d34000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc053400000000000003e404040044b000000000000000000fd00093000000000000000000003f014d000000000000000000f4f4093400000000000000000001d014e0000000000000000007084093800000000000001c1f1f1f044d00000000000000007878780d3800000000000001e1e1e1e044e00000000007c7c7c7c7c7c19340001a1a1a1a1f1f464648094b000000000000686869050c1530000000000000000404246034c00000000000000006878800d2c000000000001d1f46464605490000606869050519191918251800000000041414141414106470000000001010909090908192000000000000004142424204490000000000000105050510112400000000000003f3f3f44044a00000000000000007cc50c0d2c00000000000001e232323044b00000000000000788484841130000000000000020202021044c0000000000808080808088192c000000000212121212121064c000000000070707070848419340000000000000001c1c1c034d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c014d000000000000005c708488112c000000000000000001c20024c000000000000000000007c0534000000000000000001a20024d000000000000000000007c0538000000000000000001f22024e000000000000006884848c1134000000000000000212122034e000000000000008888888c11380000000001d1d1d232327064d000068686878788ca0a0b8252c0000000001b1b1f232529064c0000000000006c8c90a4a815300000000001e1f242a2b30064b00006c708498a4b0b8bcdc2525c26272c2c2d32393b3d3e0b460084949cacb4bce4e8f0fc291c01e24262a2c2d343a3b2e0a48008c94a4a8acc4d494a4ac292001e2028292a2d212426290a496c748c9ca4007088949ca02d2602600000021262626282e0b4800000000008490909c9cac192400000001c23232527293007490000008c8c909ca0b4dcdc2120024242425282b323238380a4700007c7c7c9494a4bcbccc2524000001c1c1c2020252a2a084b0000000000000074748494113400000000000000000001d014f)
  | 6,1 => (4,93,117,0x1b011b0000000000000000000000d8d810e0000000000000000006c6c707010700000000000000002e3434383a0a3a00000000000001616191b1b1d061e0000000000a8a8b8c0e0e0e0f040f00000000005858606470747474207c00000282c2e32383a3a3c3c3c143e0151517191b1d1e1e1e1e1e1e0c1e009090b0c0c0d0e8f8f8f8f8f860f8038385c5c5c646c78787c8080308000000001c30303038383e404012420000000001819191b202021210821000000000000c8c8e0f9090910391000000000000606868788080881c8c0000000002c323238404242461046000000000000000191d212222052400000000000000a8c8f1111918312000000000000546c74848c8c8c1c8c00000000000243038424648480e48000000000000e0e181e212424072500000000000000b0d901011928312800000000000000068788084901498000000000000034363e3e444a0c4c0000000001b1b1c1c2023252508250000000000c8d0e0e91919191841300000000006c6c8484848890902098000003236383c424448484848144a01a1a1c1e23232323232323230c2300b8b8d8e8e921212121212120612004c4c7070709090909090909030940000000243a44444446464a4a124c0000000001d1e1e1e212121260826000000000000f0f0f0f0f8f928393800000000000747c7c7c7c7c8c1ca0000000000363c3c3e3e3e424e10500000000000000001b1e1e2125052900000000000000c8d8e0f111383148000000000006868707888a0a01ca0000000000002e2e383a42464c0e520000000000013131d1d1e2326072a00000000000000d8f0f12139403150000000000000000787c94989c14ac00000000000003e4048484c4e0c560000000002020212125272729082a0000000000f0f909113131394041580000000008080888c989ca0a420ac000003c4042464c4e52525252145401f1f212327282828282828280c2800e0e10911313139494949494861480707488888c8c9ca0a4a4a4a430a800040464648484e4e50505054165400000232224242424262626290a2b0001091919191919191919395059580848488909090909090a0a8a830a803c3c4448484848484a4a50501857a1a00002023232325252525290d2b0000010901092131313131494851500000088949898989898a0a0a028a0000003e464a4a4a4a4a4a4a4a1452000000000002426262626262607290000000000000121313131313031400000000787c8c949494949494249801e1e42464646464646464646184600f0f222424242424242424240c240080808080812121212121212061280000040408888888c8c8c8c9428940000000002222224242424248104c00000000010121c1e1e1e2225082600000080888898b8b8c0c0c0c85128000004444444850506060606028980000000002224262626262c30104c00000101112121213161717170a2500000088989898989898a0a8a8511800000404848484848484848482890000000000001c2020202022260e4800000000000000e0f101010110623000000005860687888888890904908028283840404040484c586c6c307801414161a1a20202222262e2e183eb0b0b0b0b0d111111121414180d1f00585858707078889098a8a8a860f3030303440444c4c4c4c585c4834700161a1a1a2224242626262622183a0000b0c0c0e121212121212120b1f0000006060606878786878787851080000000000000303438303434188c00000000000000016181a16180a4a000000000000000000000000a0127)
  | 6,2 => (47,136,110,0x454602480000000000000000010d11140d2400000000000003e42424445054900000000f8f8fcfd0d15151c212000000003c3d3f4044444446084900000000f8f901051115151421240003c3e3f414445454646460a48f4f4fd050d15191919191918311ba3a3e4040424547474747470c47d8d8fcfcfd050d19191d1d1c3120000000040404044444646460849000000010105050511111124212400000000041414141414148074a0000000001010909090909181d2c00000003e4141424242434a084b00000000000000010505112011300000000000000000000454a024c000000000000000000012d2c092c00000000000000000000049014c0000000000000000000001180534000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011c053400000000000000000000048014e000000000000000000000000000000000000000000000000000000000000000000000000000012c052c00000000000000000000048014c0000000000000000000001240534000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011c053400000000000000000000045014e000000000000000000000000000000000000000000000000046014d000000000000000115151528112c00000000000000000464648034c000000000000000119191918113000000000000444444454747064b00000000cccccccd1d1d1d1c2127232323246464646464646460c46c8c8c8c8c91d1d1d1d1d1d1c311f333333333474747474747470c4800000000c91515151919191821240000000003434343435353507490000000000cccccccccccccc1d2800000000033333333333333074b00000000d0d0d0d0d0d0d0d0212c00000000000000033333333044c00000000000000000000cccc093000000000000000000003434024b0000000000000000000000c8053000000000000000000000030014d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031014d0000000000000000000000b80538000000000000000000000000000000000000000000000000000000000000000000000000000031014b0000000000000000000000c805300000000000000000000002f014d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030014d0000000000000000000000b805380000000000000000000000000000000000000000000000000c405340000000000000002f363737044b000000000000000000ccdcdc0d3000000000000000031383838044c000000000000c0d4d4d4e0e0192c000000033333335353939390849c8c8c8ccccdce0e8e8e90d0c311b232323232343839393b3f3f0c47cccccccccccce4e4e4e8f0f03120000333333363636393a3b3d0a4800000000d0d0d0d4e0e4ecec2124000000033353535393a3c3d08490000ccd0d0d8e8e8ecece8f029200003434343537373b37393b0a4900000000d0d4d8d4d4d8e4ec21240000000333435353536393a084a0000000000000000d0d8d8d8113000000000000000000333535034e)
  | 7,1 => (46,143,118,0x450146000000000000000000011111180d180000000000000000044444545044700000000000001050d0d151918191c00000004141414144464646460946000001090909090909151d1d1c291c000000043434343434346474709480000000000010d1111111919201d2000000000000000044444444470549000000000000000115151515201524000000000004646464646484807480000000000000000011919191811240000000000000004747474747054900000000011d1d1d1d1d1d1d1c212000000464646464646464646460a46000000011d1d1d1d1d1d1d1d1c251c00000004848484848484848480948000000000001212121212121201d2400000000000494949494949490749000000000001252525252525281d28000000000000048484848484a064b0000000000012525252525252c1d2c0000000000049494949494a4a074c00000000000000000121292d2c113000000000000000000004b4b4b034b00000000000000000000000130053000000000000000000000000000000000000000000000000000001340534000000000000000000000000000000000000000000000000000000000000000000000000000000004949024d0000000000000000000000000000000000000000000000000000000000000000000000000000000011d1c0934000000000000000004848484b044b000000000000000001212121201130000000000000000003b3b3b42044d000000000000000000f0f0f1341134000000000000000003c3c3c3c044e0000000000000000f4f4f4f4f41538000000000003e3e3e3e3e3e3e074d00000000000000000000f0f0f00d38000000000000000000000003b014e000000000000000000000000ec053400000000000000000004b4b4b034b00000000000000000000e4e4e40d300000000000000000000000049014c000000000000000000012525240d2c00000000000000000484848480449000000000001191919191919181d180000000000047474747474747074700000000000001212121212120192000000000000004848484848480649000000000000ececed092525241d2400000000000003c3c3c3c3c3c064a00000000000000f0f0f0f0f0f0192c000000000003d3d3d3d3d3d3d074b000000000000f8f8f8f8f8f8f81d30000000000000000003c3c3c3c044c00000000000000000000ececec0d2c000000000000000000000003b014c0000000000000000000000000000000000000000000000000000039014d000000000000000000000000000000000000000000000000000000000000000000000000000000000e4e4093400000000000000000000000000000000000000000000000000000000000000000000000000000000393b024d000000000000000000e8f0f0f0112c000000000000000003a3b3b3b044c000000000000000000ecececec1134000000000000000003c3c3c3c044d000000000000000000f0f0f0f011380000000000000003d3d3d3d3d054e000000000000f8f8f8f8f8f8f81d34000000000000000003d3d3d3d044e00000000000000000000f4f4f40d38000000000000000003e3e3e3e044d000000000000f0f0f8f8f8f8f81d2c0000000000000003c3f3f3f3f054c0000000000000000f5010101001530000000000003c3e3e40404041074b00000000f4f4f90505050505042527d3d3d3f4242424242423b3b3b0d46f8f8f8f9010d0d0d0cecececec351c0003e3e3f4141433c3c3c3c3c0b480000fcfd0100e8ecececececec2d200003e4040003b3b3b3b3b3b3b0b490000fc000000f0f0f0f0f0f0f02d2400000003c3c3c3c3c3c3c3c3c094800000000f4f4f4f4f4f4f4f4f42524000003e3e3e3e3e3e3e3e3e3e0a490000000000f4f4f4f4f4f4f4f421240000000000000003d3d3d3d3d054b00000000000000000000f8f8f80d340000000000000000000003c3c024f)
  | _,_ => (0,0,0,0)

def F (r k : ℕ) : ℕ → ℕ → ℕ := fun m b => bell (r+k) m b (certified stages r k)
def RO (r k : ℕ) : ℕ → Bool := rowOK (stages r (k+1)) (F r k)

theorem verified_1 : verifiedLayers7 stages 1 = true := by
  apply verifiedLayers7_intro
  intro k hk
  interval_cases k <;> rfl

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_0_0 : Holds (everyFrom (RO 2 0) 0 8 = true) := ⟨by decide +kernel⟩
theorem v_2_0 : verifyStage (stages 2 (0+1)) (F 2 0) = true :=
  verifyStage_of_rows (stages 2 (0+1)) (F 2 0) 8 rfl
    (every_append 8 (every_zero (RO 2 0)) v_2_0_0.out rfl)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_1_0 : Holds (everyFrom (RO 2 1) 0 16 = true) := ⟨by decide +kernel⟩
theorem v_2_1 : verifyStage (stages 2 (1+1)) (F 2 1) = true :=
  verifyStage_of_rows (stages 2 (1+1)) (F 2 1) 16 rfl
    (every_append 16 (every_zero (RO 2 1)) v_2_1_0.out rfl)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_2_0 : Holds (everyFrom (RO 2 2) 0 32 = true) := ⟨by decide +kernel⟩
theorem v_2_2 : verifyStage (stages 2 (2+1)) (F 2 2) = true :=
  verifyStage_of_rows (stages 2 (2+1)) (F 2 2) 32 rfl
    (every_append 32 (every_zero (RO 2 2)) v_2_2_0.out rfl)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_3_0 : Holds (everyFrom (RO 2 3) 0 58 = true) := ⟨by decide +kernel⟩
theorem v_2_3 : verifyStage (stages 2 (3+1)) (F 2 3) = true :=
  verifyStage_of_rows (stages 2 (3+1)) (F 2 3) 58 rfl
    (every_append 58 (every_zero (RO 2 3)) v_2_3_0.out rfl)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_4_0 : Holds (everyFrom (RO 2 4) 0 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_4_1 : Holds (everyFrom (RO 2 4) 36 53 = true) := ⟨by decide +kernel⟩
theorem v_2_4 : verifyStage (stages 2 (4+1)) (F 2 4) = true :=
  verifyStage_of_rows (stages 2 (4+1)) (F 2 4) 89 rfl
    (every_append 89 (every_append 36 (every_zero (RO 2 4)) v_2_4_0.out rfl) v_2_4_1.out rfl)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_5_0 : Holds (everyFrom (RO 2 5) 0 124 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_5_1 : Holds (everyFrom (RO 2 5) 124 7 = true) := ⟨by decide +kernel⟩
theorem v_2_5 : verifyStage (stages 2 (5+1)) (F 2 5) = true :=
  verifyStage_of_rows (stages 2 (5+1)) (F 2 5) 131 rfl
    (every_append 131 (every_append 124 (every_zero (RO 2 5)) v_2_5_0.out rfl) v_2_5_1.out rfl)
theorem verified_2 : verifiedLayers7 stages 2 = true := by
  apply verifiedLayers7_intro
  intro k hk
  interval_cases k
  · exact v_2_0
  · exact v_2_1
  · exact v_2_2
  · exact v_2_3
  · exact v_2_4
  · exact v_2_5

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_0_0 : Holds (everyFrom (RO 3 0) 0 16 = true) := ⟨by decide +kernel⟩
theorem v_3_0 : verifyStage (stages 3 (0+1)) (F 3 0) = true :=
  verifyStage_of_rows (stages 3 (0+1)) (F 3 0) 16 rfl
    (every_append 16 (every_zero (RO 3 0)) v_3_0_0.out rfl)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_1_0 : Holds (everyFrom (RO 3 1) 0 32 = true) := ⟨by decide +kernel⟩
theorem v_3_1 : verifyStage (stages 3 (1+1)) (F 3 1) = true :=
  verifyStage_of_rows (stages 3 (1+1)) (F 3 1) 32 rfl
    (every_append 32 (every_zero (RO 3 1)) v_3_1_0.out rfl)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_2_0 : Holds (everyFrom (RO 3 2) 0 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_2_1 : Holds (everyFrom (RO 3 2) 25 38 = true) := ⟨by decide +kernel⟩
theorem v_3_2 : verifyStage (stages 3 (2+1)) (F 3 2) = true :=
  verifyStage_of_rows (stages 3 (2+1)) (F 3 2) 63 rfl
    (every_append 63 (every_append 25 (every_zero (RO 3 2)) v_3_2_0.out rfl) v_3_2_1.out rfl)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_3_0 : Holds (everyFrom (RO 3 3) 0 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_3_1 : Holds (everyFrom (RO 3 3) 38 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_3_2 : Holds (everyFrom (RO 3 3) 48 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_3_3 : Holds (everyFrom (RO 3 3) 54 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_3_4 : Holds (everyFrom (RO 3 3) 89 12 = true) := ⟨by decide +kernel⟩
theorem v_3_3 : verifyStage (stages 3 (3+1)) (F 3 3) = true :=
  verifyStage_of_rows (stages 3 (3+1)) (F 3 3) 101 rfl
    (every_append 101 (every_append 89 (every_append 54 (every_append 48 (every_append 38 (every_zero (RO 3 3)) v_3_3_0.out rfl) v_3_3_1.out rfl) v_3_3_2.out rfl) v_3_3_3.out rfl) v_3_3_4.out rfl)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_4_0 : Holds (everyFrom (RO 3 4) 0 64 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_4_1 : Holds (everyFrom (RO 3 4) 64 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_4_2 : Holds (everyFrom (RO 3 4) 77 63 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_4_3 : Holds (everyFrom (RO 3 4) 140 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_4_4 : Holds (everyFrom (RO 3 4) 148 7 = true) := ⟨by decide +kernel⟩
theorem v_3_4 : verifyStage (stages 3 (4+1)) (F 3 4) = true :=
  verifyStage_of_rows (stages 3 (4+1)) (F 3 4) 155 rfl
    (every_append 155 (every_append 148 (every_append 140 (every_append 77 (every_append 64 (every_zero (RO 3 4)) v_3_4_0.out rfl) v_3_4_1.out rfl) v_3_4_2.out rfl) v_3_4_3.out rfl) v_3_4_4.out rfl)
theorem verified_3 : verifiedLayers7 stages 3 = true := by
  apply verifiedLayers7_intro
  intro k hk
  interval_cases k
  · exact v_3_0
  · exact v_3_1
  · exact v_3_2
  · exact v_3_3
  · exact v_3_4

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_0_0 : Holds (everyFrom (RO 4 0) 0 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_0_1 : Holds (everyFrom (RO 4 0) 19 13 = true) := ⟨by decide +kernel⟩
theorem v_4_0 : verifyStage (stages 4 (0+1)) (F 4 0) = true :=
  verifyStage_of_rows (stages 4 (0+1)) (F 4 0) 32 rfl
    (every_append 32 (every_append 19 (every_zero (RO 4 0)) v_4_0_0.out rfl) v_4_0_1.out rfl)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_1_0 : Holds (everyFrom (RO 4 1) 0 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_1_1 : Holds (everyFrom (RO 4 1) 22 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_1_2 : Holds (everyFrom (RO 4 1) 32 28 = true) := ⟨by decide +kernel⟩
theorem v_4_1 : verifyStage (stages 4 (1+1)) (F 4 1) = true :=
  verifyStage_of_rows (stages 4 (1+1)) (F 4 1) 60 rfl
    (every_append 60 (every_append 32 (every_append 22 (every_zero (RO 4 1)) v_4_1_0.out rfl) v_4_1_1.out rfl) v_4_1_2.out rfl)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_2_0 : Holds (everyFrom (RO 4 2) 0 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_2_1 : Holds (everyFrom (RO 4 2) 38 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_2_2 : Holds (everyFrom (RO 4 2) 45 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_2_3 : Holds (everyFrom (RO 4 2) 63 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_2_4 : Holds (everyFrom (RO 4 2) 83 9 = true) := ⟨by decide +kernel⟩
theorem v_4_2 : verifyStage (stages 4 (2+1)) (F 4 2) = true :=
  verifyStage_of_rows (stages 4 (2+1)) (F 4 2) 92 rfl
    (every_append 92 (every_append 83 (every_append 63 (every_append 45 (every_append 38 (every_zero (RO 4 2)) v_4_2_0.out rfl) v_4_2_1.out rfl) v_4_2_2.out rfl) v_4_2_3.out rfl) v_4_2_4.out rfl)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_3_0 : Holds (everyFrom (RO 4 3) 0 55 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_3_1 : Holds (everyFrom (RO 4 3) 55 68 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_3_2 : Holds (everyFrom (RO 4 3) 123 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_3_3 : Holds (everyFrom (RO 4 3) 129 5 = true) := ⟨by decide +kernel⟩
theorem v_4_3 : verifyStage (stages 4 (3+1)) (F 4 3) = true :=
  verifyStage_of_rows (stages 4 (3+1)) (F 4 3) 134 rfl
    (every_append 134 (every_append 129 (every_append 123 (every_append 55 (every_zero (RO 4 3)) v_4_3_0.out rfl) v_4_3_1.out rfl) v_4_3_2.out rfl) v_4_3_3.out rfl)
theorem verified_4 : verifiedLayers7 stages 4 = true := by
  apply verifiedLayers7_intro
  intro k hk
  interval_cases k
  · exact v_4_0
  · exact v_4_1
  · exact v_4_2
  · exact v_4_3

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_0_0 : Holds (everyFrom (RO 5 0) 0 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_0_1 : Holds (everyFrom (RO 5 0) 10 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_0_2 : Holds (everyFrom (RO 5 0) 21 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_0_3 : Holds (everyFrom (RO 5 0) 27 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_0_4 : Holds (everyFrom (RO 5 0) 31 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_0_5 : Holds (everyFrom (RO 5 0) 48 15 = true) := ⟨by decide +kernel⟩
theorem v_5_0 : verifyStage (stages 5 (0+1)) (F 5 0) = true :=
  verifyStage_of_rows (stages 5 (0+1)) (F 5 0) 63 rfl
    (every_append 63 (every_append 48 (every_append 31 (every_append 27 (every_append 21 (every_append 10 (every_zero (RO 5 0)) v_5_0_0.out rfl) v_5_0_1.out rfl) v_5_0_2.out rfl) v_5_0_3.out rfl) v_5_0_4.out rfl) v_5_0_5.out rfl)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_1_0 : Holds (everyFrom (RO 5 1) 0 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_1_1 : Holds (everyFrom (RO 5 1) 20 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_1_2 : Holds (everyFrom (RO 5 1) 33 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_1_3 : Holds (everyFrom (RO 5 1) 38 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_1_4 : Holds (everyFrom (RO 5 1) 40 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_1_5 : Holds (everyFrom (RO 5 1) 42 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_1_6 : Holds (everyFrom (RO 5 1) 45 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_1_7 : Holds (everyFrom (RO 5 1) 50 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_1_8 : Holds (everyFrom (RO 5 1) 58 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_1_9 : Holds (everyFrom (RO 5 1) 70 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_1_10 : Holds (everyFrom (RO 5 1) 80 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_1_11 : Holds (everyFrom (RO 5 1) 88 9 = true) := ⟨by decide +kernel⟩
theorem v_5_1 : verifyStage (stages 5 (1+1)) (F 5 1) = true :=
  verifyStage_of_rows (stages 5 (1+1)) (F 5 1) 97 rfl
    (every_append 97 (every_append 88 (every_append 80 (every_append 70 (every_append 58 (every_append 50 (every_append 45 (every_append 42 (every_append 40 (every_append 38 (every_append 33 (every_append 20 (every_zero (RO 5 1)) v_5_1_0.out rfl) v_5_1_1.out rfl) v_5_1_2.out rfl) v_5_1_3.out rfl) v_5_1_4.out rfl) v_5_1_5.out rfl) v_5_1_6.out rfl) v_5_1_7.out rfl) v_5_1_8.out rfl) v_5_1_9.out rfl) v_5_1_10.out rfl) v_5_1_11.out rfl)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_2_0 : Holds (everyFrom (RO 5 2) 0 52 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_2_1 : Holds (everyFrom (RO 5 2) 52 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_2_2 : Holds (everyFrom (RO 5 2) 62 58 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_2_3 : Holds (everyFrom (RO 5 2) 120 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_2_4 : Holds (everyFrom (RO 5 2) 133 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_2_5 : Holds (everyFrom (RO 5 2) 137 3 = true) := ⟨by decide +kernel⟩
theorem v_5_2 : verifyStage (stages 5 (2+1)) (F 5 2) = true :=
  verifyStage_of_rows (stages 5 (2+1)) (F 5 2) 140 rfl
    (every_append 140 (every_append 137 (every_append 133 (every_append 120 (every_append 62 (every_append 52 (every_zero (RO 5 2)) v_5_2_0.out rfl) v_5_2_1.out rfl) v_5_2_2.out rfl) v_5_2_3.out rfl) v_5_2_4.out rfl) v_5_2_5.out rfl)
theorem verified_5 : verifiedLayers7 stages 5 = true := by
  apply verifiedLayers7_intro
  intro k hk
  interval_cases k
  · exact v_5_0
  · exact v_5_1
  · exact v_5_2

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_0_0 : Holds (everyFrom (RO 6 0) 0 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_0_1 : Holds (everyFrom (RO 6 0) 13 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_0_2 : Holds (everyFrom (RO 6 0) 26 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_0_3 : Holds (everyFrom (RO 6 0) 37 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_0_4 : Holds (everyFrom (RO 6 0) 42 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_0_5 : Holds (everyFrom (RO 6 0) 50 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_0_6 : Holds (everyFrom (RO 6 0) 64 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_0_7 : Holds (everyFrom (RO 6 0) 78 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_0_8 : Holds (everyFrom (RO 6 0) 84 9 = true) := ⟨by decide +kernel⟩
theorem v_6_0 : verifyStage (stages 6 (0+1)) (F 6 0) = true :=
  verifyStage_of_rows (stages 6 (0+1)) (F 6 0) 93 rfl
    (every_append 93 (every_append 84 (every_append 78 (every_append 64 (every_append 50 (every_append 42 (every_append 37 (every_append 26 (every_append 13 (every_zero (RO 6 0)) v_6_0_0.out rfl) v_6_0_1.out rfl) v_6_0_2.out rfl) v_6_0_3.out rfl) v_6_0_4.out rfl) v_6_0_5.out rfl) v_6_0_6.out rfl) v_6_0_7.out rfl) v_6_0_8.out rfl)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_1_0 : Holds (everyFrom (RO 6 1) 0 55 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_1_1 : Holds (everyFrom (RO 6 1) 55 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_1_2 : Holds (everyFrom (RO 6 1) 91 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_1_3 : Holds (everyFrom (RO 6 1) 126 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_1_4 : Holds (everyFrom (RO 6 1) 131 5 = true) := ⟨by decide +kernel⟩
theorem v_6_1 : verifyStage (stages 6 (1+1)) (F 6 1) = true :=
  verifyStage_of_rows (stages 6 (1+1)) (F 6 1) 136 rfl
    (every_append 136 (every_append 131 (every_append 126 (every_append 91 (every_append 55 (every_zero (RO 6 1)) v_6_1_0.out rfl) v_6_1_1.out rfl) v_6_1_2.out rfl) v_6_1_3.out rfl) v_6_1_4.out rfl)
theorem verified_6 : verifiedLayers7 stages 6 = true := by
  apply verifiedLayers7_intro
  intro k hk
  interval_cases k
  · exact v_6_0
  · exact v_6_1

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_7_0_0 : Holds (everyFrom (RO 7 0) 0 54 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_7_0_1 : Holds (everyFrom (RO 7 0) 54 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_7_0_2 : Holds (everyFrom (RO 7 0) 64 57 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_7_0_3 : Holds (everyFrom (RO 7 0) 121 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_7_0_4 : Holds (everyFrom (RO 7 0) 135 8 = true) := ⟨by decide +kernel⟩
theorem v_7_0 : verifyStage (stages 7 (0+1)) (F 7 0) = true :=
  verifyStage_of_rows (stages 7 (0+1)) (F 7 0) 143 rfl
    (every_append 143 (every_append 135 (every_append 121 (every_append 64 (every_append 54 (every_zero (RO 7 0)) v_7_0_0.out rfl) v_7_0_1.out rfl) v_7_0_2.out rfl) v_7_0_3.out rfl) v_7_0_4.out rfl)
theorem verified_7 : verifiedLayers7 stages 7 = true := by
  apply verifiedLayers7_intro
  intro k hk
  interval_cases k
  · exact v_7_0

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
theorem verified (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : verifiedLayers7 stages r = true := by
  interval_cases r
  · exact verified_1
  · exact verified_2
  · exact verified_3
  · exact verified_4
  · exact verified_5
  · exact verified_6
  · exact verified_7
end St0

namespace B152

def cut : ℕ → ℕ | 1 => 0 | 2 => 174 | 3 => 212 | 4 => 181 | 5 => 174 | 6 => 179 | 7 => 178 | _ => 0
def cb : ℕ → ℕ | 1 => 0 | 2 => 25 | 3 => 44 | 4 => 74 | 5 => 98 | 6 => 122 | 7 => 132 | 8 => 152 | _ => 0
theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cut r ≤ 512 := by interval_cases r <;> decide
theorem cb_le_N (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cb r ≤ 159 := by interval_cases r <;> decide
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
theorem cert (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cb r ≤ bellGap 8 (159 - 152) (cut r) 152 (certified St0.stages r (8 - r)) := by
  interval_cases r
  · exact Nat.zero_le _
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

noncomputable def K1 := k1 (Nat.pow 2 0)
noncomputable def K2 := k2 (Nat.pow 2 0) (Nat.pow 2 25)
noncomputable def K3 := k3 (Nat.pow 2 0) (Nat.pow 2 25) (Nat.pow 2 44)
noncomputable def K4 := k4 (Nat.pow 2 0) (Nat.pow 2 25) (Nat.pow 2 44) (Nat.pow 2 74)
noncomputable def K5 := k5 (Nat.pow 2 0) (Nat.pow 2 25) (Nat.pow 2 44) (Nat.pow 2 74) (Nat.pow 2 98)
noncomputable def K6 := k6 (Nat.pow 2 0) (Nat.pow 2 25) (Nat.pow 2 44) (Nat.pow 2 74) (Nat.pow 2 98) (Nat.pow 2 122)

theorem comp2 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 2 K2 := by have h := k2_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 25 from rfl] at h; exact h
theorem R2 {A : Finset ℕ} (c : Ctx A 159 cb) {lo hi a F : ℕ} (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false) (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true) (hst : St A 2 a (fcommon F (Nat.pow 2 a))) : False := Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))
theorem comp3 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 3 K3 := by have h := k3_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 25 from rfl, show cb 3 = 44 from rfl] at h; exact h
theorem R3 {A : Finset ℕ} (c : Ctx A 159 cb) {lo hi a F : ℕ} (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false) (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true) (hst : St A 3 a (fcommon F (Nat.pow 2 a))) : False := Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))
theorem comp4 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 4 K4 := by have h := k4_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 25 from rfl, show cb 3 = 44 from rfl, show cb 4 = 74 from rfl] at h; exact h
theorem R4 {A : Finset ℕ} (c : Ctx A 159 cb) {lo hi a F : ℕ} (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false) (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true) (hst : St A 4 a (fcommon F (Nat.pow 2 a))) : False := Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))
theorem comp5 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 5 K5 := by have h := k5_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 25 from rfl, show cb 3 = 44 from rfl, show cb 4 = 74 from rfl, show cb 5 = 98 from rfl] at h; exact h
theorem R5 {A : Finset ℕ} (c : Ctx A 159 cb) {lo hi a F : ℕ} (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false) (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true) (hst : St A 5 a (fcommon F (Nat.pow 2 a))) : False := Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))
theorem comp6 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 6 K6 := by have h := k6_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 25 from rfl, show cb 3 = 44 from rfl, show cb 4 = 74 from rfl, show cb 5 = 98 from rfl, show cb 6 = 122 from rfl] at h; exact h

abbrev Fb152 : Nat := fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 152)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_0 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 126) (fcommon Fb152 (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_1 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 129) (fcommon Fb152 (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_2 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon Fb152 (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_3 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon Fb152 (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_4 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 125) (fcommon Fb152 (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_5 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 129) (fcommon Fb152 (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_6 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon Fb152 (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_7 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon Fb152 (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_8 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 125) (fcommon Fb152 (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_9 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 129) (fcommon Fb152 (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_10 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon Fb152 (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_11 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon Fb152 (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_12 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon Fb152 (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_13 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 125) (fcommon Fb152 (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_14 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 129) (fcommon Fb152 (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_15 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon Fb152 (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_16 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon Fb152 (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_17 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon Fb152 (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_18 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 125) (fcommon Fb152 (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_19 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 127) (fcommon Fb152 (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_20 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 130) (fcommon Fb152 (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_21 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon Fb152 (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_22 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon Fb152 (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_23 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon Fb152 (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_24 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon Fb152 (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_25 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 124) (fcommon Fb152 (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_26 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 127) (fcommon Fb152 (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_27 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon Fb152 (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_28 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 132) (fcommon Fb152 (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_29 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon Fb152 (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_30 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon Fb152 (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_31 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon Fb152 (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_32 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon Fb152 (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_33 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 125) (fcommon Fb152 (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_34 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 128) (fcommon Fb152 (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_35 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon Fb152 (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_36 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 133) (fcommon Fb152 (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_37 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon Fb152 (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_38 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon Fb152 (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_39 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon Fb152 (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_40 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon Fb152 (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_41 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 125) (fcommon Fb152 (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_42 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 127) (fcommon Fb152 (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_43 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon Fb152 (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_44 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon Fb152 (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_45 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon Fb152 (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_46 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon Fb152 (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_47 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon Fb152 (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_48 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon Fb152 (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_49 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon Fb152 (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_50 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon Fb152 (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_51 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon Fb152 (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_52 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 125) (fcommon Fb152 (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_53 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 127) (fcommon Fb152 (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_54 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon Fb152 (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_55 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon Fb152 (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_56 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon Fb152 (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_57 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 134) (fcommon Fb152 (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_58 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon Fb152 (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_59 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon Fb152 (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_60 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon Fb152 (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_61 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon Fb152 (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_62 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon Fb152 (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_63 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon Fb152 (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_64 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 125) (fcommon Fb152 (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_65 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 128) (fcommon Fb152 (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_66 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon Fb152 (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_67 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon Fb152 (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_68 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon Fb152 (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_69 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon Fb152 (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_70 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon Fb152 (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_71 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon Fb152 (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_72 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon Fb152 (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_73 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon Fb152 (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_74 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon Fb152 (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_75 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon Fb152 (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_76 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 125) (fcommon Fb152 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_77 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 127) (fcommon Fb152 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_78 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon Fb152 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_79 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon Fb152 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_80 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon Fb152 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_81 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon Fb152 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_82 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon Fb152 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_83 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon Fb152 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_84 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon Fb152 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_85 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon Fb152 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_86 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon Fb152 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_87 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon Fb152 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_88 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon Fb152 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_89 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon Fb152 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_90 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 126) (fcommon Fb152 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_91 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon Fb152 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_92 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon Fb152 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_93 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon Fb152 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_94 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon Fb152 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_95 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon Fb152 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_96 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 137) (fcommon Fb152 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_97 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon Fb152 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_98 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon Fb152 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_99 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon Fb152 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_100 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon Fb152 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_101 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon Fb152 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_102 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon Fb152 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_103 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 125) (fcommon Fb152 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_104 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 128) (fcommon Fb152 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_105 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon Fb152 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_106 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon Fb152 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_107 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon Fb152 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_108 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon Fb152 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_109 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon Fb152 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_110 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon Fb152 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_111 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon Fb152 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_112 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 133) (fcommon (fcommon Fb152 (Nat.pow 2 144)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_113 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 136) (fcommon (fcommon Fb152 (Nat.pow 2 144)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_114 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 139) (fcommon Fb152 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_115 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon Fb152 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_116 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon Fb152 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_117 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon Fb152 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_118 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon Fb152 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_119 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon Fb152 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_120 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 124) (fcommon Fb152 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_121 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 125) (fcommon Fb152 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_122 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 126) (fcommon Fb152 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_123 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 127) (fcommon Fb152 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_124 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon Fb152 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_125 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon Fb152 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_126 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon Fb152 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_127 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon Fb152 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_128 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 118) (fcommon (fcommon Fb152 (Nat.pow 2 145)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_129 : Holds (levelK K4 (Nat.pow 2 118) (Nat.pow 2 130) (fcommon (fcommon Fb152 (Nat.pow 2 145)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_130 : Holds (levelK K4 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon Fb152 (Nat.pow 2 145)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_131 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 131) (fcommon (fcommon Fb152 (Nat.pow 2 145)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_132 : Holds (levelK K4 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon Fb152 (Nat.pow 2 145)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_133 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 131) (fcommon (fcommon Fb152 (Nat.pow 2 145)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_134 : Holds (levelK K4 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon Fb152 (Nat.pow 2 145)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_135 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 131) (fcommon (fcommon Fb152 (Nat.pow 2 145)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_136 : Holds (levelK K4 (Nat.pow 2 131) (Nat.pow 2 134) (fcommon (fcommon Fb152 (Nat.pow 2 145)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_137 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 132) (fcommon (fcommon Fb152 (Nat.pow 2 145)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_138 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 135) (fcommon (fcommon Fb152 (Nat.pow 2 145)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_139 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 134) (fcommon (fcommon Fb152 (Nat.pow 2 145)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_140 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon Fb152 (Nat.pow 2 145)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_141 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 134) (fcommon (fcommon Fb152 (Nat.pow 2 145)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_142 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 137) (fcommon (fcommon Fb152 (Nat.pow 2 145)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_143 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon Fb152 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_144 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 131) (fcommon (fcommon Fb152 (Nat.pow 2 145)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_145 : Holds (levelK K4 (Nat.pow 2 131) (Nat.pow 2 139) (fcommon (fcommon Fb152 (Nat.pow 2 145)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_146 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 132) (fcommon (fcommon Fb152 (Nat.pow 2 145)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_147 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 140) (fcommon (fcommon Fb152 (Nat.pow 2 145)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_148 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 131) (fcommon (fcommon Fb152 (Nat.pow 2 145)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_149 : Holds (levelK K4 (Nat.pow 2 131) (Nat.pow 2 141) (fcommon (fcommon Fb152 (Nat.pow 2 145)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_150 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 132) (fcommon (fcommon Fb152 (Nat.pow 2 145)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_151 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 142) (fcommon (fcommon Fb152 (Nat.pow 2 145)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_152 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 133) (fcommon (fcommon Fb152 (Nat.pow 2 145)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_153 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 143) (fcommon (fcommon Fb152 (Nat.pow 2 145)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_154 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 133) (fcommon (fcommon Fb152 (Nat.pow 2 145)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_155 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 144) (fcommon (fcommon Fb152 (Nat.pow 2 145)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_156 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 125) (fcommon Fb152 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_157 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 128) (fcommon Fb152 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_158 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon Fb152 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_159 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon Fb152 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_160 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon Fb152 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_161 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon Fb152 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_162 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon Fb152 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_163 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon Fb152 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_164 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon Fb152 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_165 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon Fb152 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_166 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon Fb152 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_167 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 132) (fcommon (fcommon Fb152 (Nat.pow 2 146)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_168 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 140) (fcommon (fcommon Fb152 (Nat.pow 2 146)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_169 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon Fb152 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_170 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon Fb152 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_171 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon Fb152 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_172 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon Fb152 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_173 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 133) (fcommon (fcommon Fb152 (Nat.pow 2 146)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_174 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 145) (fcommon (fcommon Fb152 (Nat.pow 2 146)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_175 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 126) (fcommon Fb152 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_176 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon Fb152 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_177 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon Fb152 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_178 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon Fb152 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_179 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon Fb152 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_180 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon Fb152 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_181 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon Fb152 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_182 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon Fb152 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_183 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon Fb152 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_184 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon Fb152 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_185 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon Fb152 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_186 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 141) (fcommon Fb152 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_187 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon Fb152 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_188 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 133) (fcommon (fcommon Fb152 (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_189 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 142) (fcommon (fcommon Fb152 (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_190 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon Fb152 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_191 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon Fb152 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_192 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 132) (fcommon (fcommon Fb152 (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_193 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 145) (fcommon (fcommon Fb152 (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_194 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 144) (fcommon (fcommon Fb152 (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_195 : Holds (levelK K4 (Nat.pow 2 144) (Nat.pow 2 146) (fcommon (fcommon Fb152 (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_196 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 125) (fcommon Fb152 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_197 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 128) (fcommon Fb152 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_198 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon Fb152 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_199 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon Fb152 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_200 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon Fb152 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_201 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon Fb152 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_202 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon Fb152 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_203 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon Fb152 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_204 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 134) (fcommon (fcommon Fb152 (Nat.pow 2 148)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_205 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 137) (fcommon (fcommon Fb152 (Nat.pow 2 148)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_206 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon Fb152 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_207 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon Fb152 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_208 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 142) (fcommon Fb152 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_209 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon Fb152 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_210 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon Fb152 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_211 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 131) (fcommon (fcommon Fb152 (Nat.pow 2 148)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_212 : Holds (levelK K4 (Nat.pow 2 131) (Nat.pow 2 144) (fcommon (fcommon Fb152 (Nat.pow 2 148)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_213 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 132) (fcommon (fcommon Fb152 (Nat.pow 2 148)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_214 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 145) (fcommon (fcommon Fb152 (Nat.pow 2 148)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_215 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 145) (fcommon (fcommon Fb152 (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_216 : Holds (levelK K4 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon (fcommon Fb152 (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_217 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 146) (fcommon (fcommon Fb152 (Nat.pow 2 148)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_218 : Holds (levelK K4 (Nat.pow 2 146) (Nat.pow 2 147) (fcommon (fcommon Fb152 (Nat.pow 2 148)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_219 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 126) (fcommon Fb152 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_220 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 129) (fcommon Fb152 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_221 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon Fb152 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_222 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon Fb152 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_223 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon Fb152 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_224 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon Fb152 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_225 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon Fb152 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_226 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon Fb152 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_227 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon Fb152 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_228 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon Fb152 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_229 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 134) (fcommon (fcommon Fb152 (Nat.pow 2 149)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_230 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 139) (fcommon (fcommon Fb152 (Nat.pow 2 149)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_231 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon Fb152 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_232 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 143) (fcommon Fb152 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_233 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon Fb152 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_234 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon Fb152 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_235 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 132) (fcommon (fcommon Fb152 (Nat.pow 2 149)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_236 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 145) (fcommon (fcommon Fb152 (Nat.pow 2 149)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_237 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 133) (fcommon (fcommon Fb152 (Nat.pow 2 149)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_238 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 146) (fcommon (fcommon Fb152 (Nat.pow 2 149)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_239 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 145) (fcommon (fcommon Fb152 (Nat.pow 2 149)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_240 : Holds (levelK K4 (Nat.pow 2 145) (Nat.pow 2 147) (fcommon (fcommon Fb152 (Nat.pow 2 149)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_241 : Holds (levelK K5 (Nat.pow 2 148) (Nat.pow 2 149) (fcommon Fb152 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_242 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 125) (fcommon Fb152 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_243 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 128) (fcommon Fb152 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_244 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon Fb152 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_245 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon Fb152 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_246 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon Fb152 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_247 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon Fb152 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_248 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon Fb152 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_249 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon Fb152 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_250 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon Fb152 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_251 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon Fb152 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_252 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon Fb152 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_253 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon Fb152 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_254 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 130) (fcommon (fcommon Fb152 (Nat.pow 2 150)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_255 : Holds (levelK K4 (Nat.pow 2 130) (Nat.pow 2 141) (fcommon (fcommon Fb152 (Nat.pow 2 150)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_256 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 144) (fcommon Fb152 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_257 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon Fb152 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_258 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 132) (fcommon (fcommon Fb152 (Nat.pow 2 150)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_259 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 145) (fcommon (fcommon Fb152 (Nat.pow 2 150)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_260 : Holds (levelK K5 (Nat.pow 2 146) (Nat.pow 2 147) (fcommon Fb152 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_261 : Holds (levelK K5 (Nat.pow 2 147) (Nat.pow 2 148) (fcommon Fb152 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_262 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 132) (fcommon (fcommon Fb152 (Nat.pow 2 150)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_263 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 145) (fcommon (fcommon Fb152 (Nat.pow 2 150)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_264 : Holds (levelK K4 (Nat.pow 2 145) (Nat.pow 2 148) (fcommon (fcommon Fb152 (Nat.pow 2 150)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_265 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 148) (fcommon (fcommon Fb152 (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_266 : Holds (levelK K4 (Nat.pow 2 148) (Nat.pow 2 149) (fcommon (fcommon Fb152 (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_267 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 125) (fcommon Fb152 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_268 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 128) (fcommon Fb152 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_269 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon Fb152 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_270 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon Fb152 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_271 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon Fb152 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_272 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon Fb152 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_273 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon Fb152 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_274 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon Fb152 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_275 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon Fb152 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_276 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon Fb152 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_277 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon Fb152 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_278 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon Fb152 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_279 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon Fb152 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_280 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 133) (fcommon (fcommon Fb152 (Nat.pow 2 151)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_281 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 143) (fcommon (fcommon Fb152 (Nat.pow 2 151)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_282 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon Fb152 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_283 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 132) (fcommon (fcommon Fb152 (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_284 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 145) (fcommon (fcommon Fb152 (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_285 : Holds (levelK K5 (Nat.pow 2 146) (Nat.pow 2 147) (fcommon Fb152 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_286 : Holds (levelK K5 (Nat.pow 2 147) (Nat.pow 2 148) (fcommon Fb152 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_287 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 143) (fcommon (fcommon Fb152 (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_288 : Holds (levelK K4 (Nat.pow 2 143) (Nat.pow 2 148) (fcommon (fcommon Fb152 (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_289 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 147) (fcommon (fcommon Fb152 (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_290 : Holds (levelK K4 (Nat.pow 2 147) (Nat.pow 2 149) (fcommon (fcommon Fb152 (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_291 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 134) (fcommon (fcommon Fb152 (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_292 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 147) (fcommon (fcommon Fb152 (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c152_293 : Holds (levelK K4 (Nat.pow 2 147) (Nat.pow 2 150) (fcommon (fcommon Fb152 (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

theorem a_132 {A : Finset ℕ} (c : Ctx A 159 cb) (hst : St A 6 132 (fcommon Fb152 (Nat.pow 2 132))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 122 ≤ d := h1
  rcases Nat.lt_or_ge d 129 with g | g
  ·
    rcases Nat.lt_or_ge d 126 with g | g
    ·
      exact R5 c c152_0.out (by omega) (by omega) hf hst
    ·
      exact R5 c c152_1.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 131 with g | g
    ·
      exact R5 c c152_2.out (by omega) (by omega) hf hst
    ·
      exact R5 c c152_3.out (by omega) (by omega) hf hst
theorem a_133 {A : Finset ℕ} (c : Ctx A 159 cb) (hst : St A 6 133 (fcommon Fb152 (Nat.pow 2 133))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 122 ≤ d := h1
  rcases Nat.lt_or_ge d 129 with g | g
  ·
    rcases Nat.lt_or_ge d 125 with g | g
    ·
      exact R5 c c152_4.out (by omega) (by omega) hf hst
    ·
      exact R5 c c152_5.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 131 with g | g
    ·
      exact R5 c c152_6.out (by omega) (by omega) hf hst
    ·
      exact R5 c c152_7.out (by omega) (by omega) hf hst
theorem a_134 {A : Finset ℕ} (c : Ctx A 159 cb) (hst : St A 6 134 (fcommon Fb152 (Nat.pow 2 134))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 122 ≤ d := h1
  rcases Nat.lt_or_ge d 129 with g | g
  ·
    rcases Nat.lt_or_ge d 125 with g | g
    ·
      exact R5 c c152_8.out (by omega) (by omega) hf hst
    ·
      exact R5 c c152_9.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 131 with g | g
    ·
      exact R5 c c152_10.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 133 with g | g
      ·
        exact R5 c c152_11.out (by omega) (by omega) hf hst
      ·
        exact R5 c c152_12.out (by omega) (by omega) hf hst
theorem a_135 {A : Finset ℕ} (c : Ctx A 159 cb) (hst : St A 6 135 (fcommon Fb152 (Nat.pow 2 135))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 122 ≤ d := h1
  rcases Nat.lt_or_ge d 129 with g | g
  ·
    rcases Nat.lt_or_ge d 125 with g | g
    ·
      exact R5 c c152_13.out (by omega) (by omega) hf hst
    ·
      exact R5 c c152_14.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 131 with g | g
    ·
      exact R5 c c152_15.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 133 with g | g
      ·
        exact R5 c c152_16.out (by omega) (by omega) hf hst
      ·
        exact R5 c c152_17.out (by omega) (by omega) hf hst
theorem a_136 {A : Finset ℕ} (c : Ctx A 159 cb) (hst : St A 6 136 (fcommon Fb152 (Nat.pow 2 136))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 122 ≤ d := h1
  rcases Nat.lt_or_ge d 130 with g | g
  ·
    rcases Nat.lt_or_ge d 125 with g | g
    ·
      exact R5 c c152_18.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 127 with g | g
      ·
        exact R5 c c152_19.out (by omega) (by omega) hf hst
      ·
        exact R5 c c152_20.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 134 with g | g
    ·
      rcases Nat.lt_or_ge d 132 with g | g
      ·
        exact R5 c c152_21.out (by omega) (by omega) hf hst
      ·
        exact R5 c c152_22.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 135 with g | g
      ·
        exact R5 c c152_23.out (by omega) (by omega) hf hst
      ·
        exact R5 c c152_24.out (by omega) (by omega) hf hst
theorem a_137 {A : Finset ℕ} (c : Ctx A 159 cb) (hst : St A 6 137 (fcommon Fb152 (Nat.pow 2 137))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 122 ≤ d := h1
  rcases Nat.lt_or_ge d 132 with g | g
  ·
    rcases Nat.lt_or_ge d 127 with g | g
    ·
      rcases Nat.lt_or_ge d 124 with g | g
      ·
        exact R5 c c152_25.out (by omega) (by omega) hf hst
      ·
        exact R5 c c152_26.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 129 with g | g
      ·
        exact R5 c c152_27.out (by omega) (by omega) hf hst
      ·
        exact R5 c c152_28.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 135 with g | g
    ·
      rcases Nat.lt_or_ge d 134 with g | g
      ·
        exact R5 c c152_29.out (by omega) (by omega) hf hst
      ·
        exact R5 c c152_30.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 136 with g | g
      ·
        exact R5 c c152_31.out (by omega) (by omega) hf hst
      ·
        exact R5 c c152_32.out (by omega) (by omega) hf hst
theorem a_138 {A : Finset ℕ} (c : Ctx A 159 cb) (hst : St A 6 138 (fcommon Fb152 (Nat.pow 2 138))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 122 ≤ d := h1
  rcases Nat.lt_or_ge d 133 with g | g
  ·
    rcases Nat.lt_or_ge d 128 with g | g
    ·
      rcases Nat.lt_or_ge d 125 with g | g
      ·
        exact R5 c c152_33.out (by omega) (by omega) hf hst
      ·
        exact R5 c c152_34.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 130 with g | g
      ·
        exact R5 c c152_35.out (by omega) (by omega) hf hst
      ·
        exact R5 c c152_36.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 136 with g | g
    ·
      rcases Nat.lt_or_ge d 135 with g | g
      ·
        exact R5 c c152_37.out (by omega) (by omega) hf hst
      ·
        exact R5 c c152_38.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 137 with g | g
      ·
        exact R5 c c152_39.out (by omega) (by omega) hf hst
      ·
        exact R5 c c152_40.out (by omega) (by omega) hf hst
theorem a_139 {A : Finset ℕ} (c : Ctx A 159 cb) (hst : St A 6 139 (fcommon Fb152 (Nat.pow 2 139))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 122 ≤ d := h1
  rcases Nat.lt_or_ge d 133 with g | g
  ·
    rcases Nat.lt_or_ge d 127 with g | g
    ·
      rcases Nat.lt_or_ge d 125 with g | g
      ·
        exact R5 c c152_41.out (by omega) (by omega) hf hst
      ·
        exact R5 c c152_42.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 129 with g | g
      ·
        exact R5 c c152_43.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 131 with g | g
        ·
          exact R5 c c152_44.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_45.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 136 with g | g
    ·
      rcases Nat.lt_or_ge d 134 with g | g
      ·
        exact R5 c c152_46.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 135 with g | g
        ·
          exact R5 c c152_47.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_48.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 137 with g | g
      ·
        exact R5 c c152_49.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 138 with g | g
        ·
          exact R5 c c152_50.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_51.out (by omega) (by omega) hf hst
theorem a_140 {A : Finset ℕ} (c : Ctx A 159 cb) (hst : St A 6 140 (fcommon Fb152 (Nat.pow 2 140))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 122 ≤ d := h1
  rcases Nat.lt_or_ge d 134 with g | g
  ·
    rcases Nat.lt_or_ge d 128 with g | g
    ·
      rcases Nat.lt_or_ge d 125 with g | g
      ·
        exact R5 c c152_52.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 127 with g | g
        ·
          exact R5 c c152_53.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_54.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 129 with g | g
      ·
        exact R5 c c152_55.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 131 with g | g
        ·
          exact R5 c c152_56.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_57.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 137 with g | g
    ·
      rcases Nat.lt_or_ge d 135 with g | g
      ·
        exact R5 c c152_58.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 136 with g | g
        ·
          exact R5 c c152_59.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_60.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 138 with g | g
      ·
        exact R5 c c152_61.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 139 with g | g
        ·
          exact R5 c c152_62.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_63.out (by omega) (by omega) hf hst
theorem a_141 {A : Finset ℕ} (c : Ctx A 159 cb) (hst : St A 6 141 (fcommon Fb152 (Nat.pow 2 141))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 122 ≤ d := h1
  rcases Nat.lt_or_ge d 135 with g | g
  ·
    rcases Nat.lt_or_ge d 130 with g | g
    ·
      rcases Nat.lt_or_ge d 125 with g | g
      ·
        exact R5 c c152_64.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 128 with g | g
        ·
          exact R5 c c152_65.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_66.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 131 with g | g
      ·
        exact R5 c c152_67.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 133 with g | g
        ·
          exact R5 c c152_68.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_69.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 138 with g | g
    ·
      rcases Nat.lt_or_ge d 136 with g | g
      ·
        exact R5 c c152_70.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 137 with g | g
        ·
          exact R5 c c152_71.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_72.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 139 with g | g
      ·
        exact R5 c c152_73.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 140 with g | g
        ·
          exact R5 c c152_74.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_75.out (by omega) (by omega) hf hst
theorem a_142 {A : Finset ℕ} (c : Ctx A 159 cb) (hst : St A 6 142 (fcommon Fb152 (Nat.pow 2 142))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 122 ≤ d := h1
  rcases Nat.lt_or_ge d 134 with g | g
  ·
    rcases Nat.lt_or_ge d 129 with g | g
    ·
      rcases Nat.lt_or_ge d 125 with g | g
      ·
        exact R5 c c152_76.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 127 with g | g
        ·
          exact R5 c c152_77.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_78.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 132 with g | g
      ·
        rcases Nat.lt_or_ge d 131 with g | g
        ·
          exact R5 c c152_79.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_80.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 133 with g | g
        ·
          exact R5 c c152_81.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_82.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 138 with g | g
    ·
      rcases Nat.lt_or_ge d 136 with g | g
      ·
        exact R5 c c152_83.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 137 with g | g
        ·
          exact R5 c c152_84.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_85.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 140 with g | g
      ·
        rcases Nat.lt_or_ge d 139 with g | g
        ·
          exact R5 c c152_86.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_87.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 141 with g | g
        ·
          exact R5 c c152_88.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_89.out (by omega) (by omega) hf hst
theorem a_143 {A : Finset ℕ} (c : Ctx A 159 cb) (hst : St A 6 143 (fcommon Fb152 (Nat.pow 2 143))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 122 ≤ d := h1
  rcases Nat.lt_or_ge d 135 with g | g
  ·
    rcases Nat.lt_or_ge d 130 with g | g
    ·
      rcases Nat.lt_or_ge d 126 with g | g
      ·
        exact R5 c c152_90.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 128 with g | g
        ·
          exact R5 c c152_91.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_92.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 132 with g | g
      ·
        exact R5 c c152_93.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 134 with g | g
        ·
          exact R5 c c152_94.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_95.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 139 with g | g
    ·
      rcases Nat.lt_or_ge d 137 with g | g
      ·
        exact R5 c c152_96.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 138 with g | g
        ·
          exact R5 c c152_97.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_98.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 141 with g | g
      ·
        rcases Nat.lt_or_ge d 140 with g | g
        ·
          exact R5 c c152_99.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_100.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 142 with g | g
        ·
          exact R5 c c152_101.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_102.out (by omega) (by omega) hf hst
theorem a_144 {A : Finset ℕ} (c : Ctx A 159 cb) (hst : St A 6 144 (fcommon Fb152 (Nat.pow 2 144))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 122 ≤ d := h1
  rcases Nat.lt_or_ge d 135 with g | g
  ·
    rcases Nat.lt_or_ge d 130 with g | g
    ·
      rcases Nat.lt_or_ge d 128 with g | g
      ·
        rcases Nat.lt_or_ge d 125 with g | g
        ·
          exact R5 c c152_103.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_104.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 129 with g | g
        ·
          exact R5 c c152_105.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_106.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 133 with g | g
      ·
        rcases Nat.lt_or_ge d 132 with g | g
        ·
          exact R5 c c152_107.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_108.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 134 with g | g
        ·
          exact R5 c c152_109.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_110.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 140 with g | g
    ·
      rcases Nat.lt_or_ge d 137 with g | g
      ·
        rcases Nat.lt_or_ge d 136 with g | g
        ·
          exact R5 c c152_111.out (by omega) (by omega) hf hst
        ·
          obtain rfl : d = 136 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 98 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 133 with g | g
          ·
            exact R4 c c152_112.out (by omega) (by omega) hf hst
          ·
            exact R4 c c152_113.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 139 with g | g
        ·
          exact R5 c c152_114.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_115.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 142 with g | g
      ·
        rcases Nat.lt_or_ge d 141 with g | g
        ·
          exact R5 c c152_116.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_117.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 143 with g | g
        ·
          exact R5 c c152_118.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_119.out (by omega) (by omega) hf hst
theorem a_145 {A : Finset ℕ} (c : Ctx A 159 cb) (hst : St A 6 145 (fcommon Fb152 (Nat.pow 2 145))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 122 ≤ d := h1
  rcases Nat.lt_or_ge d 134 with g | g
  ·
    rcases Nat.lt_or_ge d 128 with g | g
    ·
      rcases Nat.lt_or_ge d 125 with g | g
      ·
        rcases Nat.lt_or_ge d 124 with g | g
        ·
          exact R5 c c152_120.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_121.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 126 with g | g
        ·
          exact R5 c c152_122.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 127 with g | g
          ·
            exact R5 c c152_123.out (by omega) (by omega) hf hst
          ·
            exact R5 c c152_124.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 131 with g | g
      ·
        rcases Nat.lt_or_ge d 129 with g | g
        ·
          exact R5 c c152_125.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 130 with g | g
          ·
            exact R5 c c152_126.out (by omega) (by omega) hf hst
          ·
            exact R5 c c152_127.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 132 with g | g
        ·
          obtain rfl : d = 131 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 98 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 118 with g | g
          ·
            exact R4 c c152_128.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge x5 130 with g | g
            ·
              exact R4 c c152_129.out (by omega) (by omega) hf hst
            ·
              exact R4 c c152_130.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 133 with g | g
          ·
            obtain rfl : d = 132 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 131 with g | g
            ·
              exact R4 c c152_131.out (by omega) (by omega) hf hst
            ·
              exact R4 c c152_132.out (by omega) (by omega) hf hst
          ·
            obtain rfl : d = 133 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 131 with g | g
            ·
              exact R4 c c152_133.out (by omega) (by omega) hf hst
            ·
              exact R4 c c152_134.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 139 with g | g
    ·
      rcases Nat.lt_or_ge d 136 with g | g
      ·
        rcases Nat.lt_or_ge d 135 with g | g
        ·
          obtain rfl : d = 134 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 98 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 131 with g | g
          ·
            exact R4 c c152_135.out (by omega) (by omega) hf hst
          ·
            exact R4 c c152_136.out (by omega) (by omega) hf hst
        ·
          obtain rfl : d = 135 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 98 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 132 with g | g
          ·
            exact R4 c c152_137.out (by omega) (by omega) hf hst
          ·
            exact R4 c c152_138.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 137 with g | g
        ·
          obtain rfl : d = 136 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 98 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 134 with g | g
          ·
            exact R4 c c152_139.out (by omega) (by omega) hf hst
          ·
            exact R4 c c152_140.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 138 with g | g
          ·
            obtain rfl : d = 137 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 134 with g | g
            ·
              exact R4 c c152_141.out (by omega) (by omega) hf hst
            ·
              exact R4 c c152_142.out (by omega) (by omega) hf hst
          ·
            exact R5 c c152_143.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 142 with g | g
      ·
        rcases Nat.lt_or_ge d 140 with g | g
        ·
          obtain rfl : d = 139 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 98 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 131 with g | g
          ·
            exact R4 c c152_144.out (by omega) (by omega) hf hst
          ·
            exact R4 c c152_145.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 141 with g | g
          ·
            obtain rfl : d = 140 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 132 with g | g
            ·
              exact R4 c c152_146.out (by omega) (by omega) hf hst
            ·
              exact R4 c c152_147.out (by omega) (by omega) hf hst
          ·
            obtain rfl : d = 141 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 131 with g | g
            ·
              exact R4 c c152_148.out (by omega) (by omega) hf hst
            ·
              exact R4 c c152_149.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 143 with g | g
        ·
          obtain rfl : d = 142 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 98 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 132 with g | g
          ·
            exact R4 c c152_150.out (by omega) (by omega) hf hst
          ·
            exact R4 c c152_151.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 144 with g | g
          ·
            obtain rfl : d = 143 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 133 with g | g
            ·
              exact R4 c c152_152.out (by omega) (by omega) hf hst
            ·
              exact R4 c c152_153.out (by omega) (by omega) hf hst
          ·
            obtain rfl : d = 144 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 133 with g | g
            ·
              exact R4 c c152_154.out (by omega) (by omega) hf hst
            ·
              exact R4 c c152_155.out (by omega) (by omega) hf hst
theorem a_146 {A : Finset ℕ} (c : Ctx A 159 cb) (hst : St A 6 146 (fcommon Fb152 (Nat.pow 2 146))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 122 ≤ d := h1
  rcases Nat.lt_or_ge d 136 with g | g
  ·
    rcases Nat.lt_or_ge d 132 with g | g
    ·
      rcases Nat.lt_or_ge d 128 with g | g
      ·
        rcases Nat.lt_or_ge d 125 with g | g
        ·
          exact R5 c c152_156.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_157.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 130 with g | g
        ·
          exact R5 c c152_158.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_159.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 134 with g | g
      ·
        rcases Nat.lt_or_ge d 133 with g | g
        ·
          exact R5 c c152_160.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_161.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 135 with g | g
        ·
          exact R5 c c152_162.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_163.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 141 with g | g
    ·
      rcases Nat.lt_or_ge d 138 with g | g
      ·
        rcases Nat.lt_or_ge d 137 with g | g
        ·
          exact R5 c c152_164.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_165.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 140 with g | g
        ·
          exact R5 c c152_166.out (by omega) (by omega) hf hst
        ·
          obtain rfl : d = 140 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 98 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 132 with g | g
          ·
            exact R4 c c152_167.out (by omega) (by omega) hf hst
          ·
            exact R4 c c152_168.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 143 with g | g
      ·
        rcases Nat.lt_or_ge d 142 with g | g
        ·
          exact R5 c c152_169.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_170.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 144 with g | g
        ·
          exact R5 c c152_171.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 145 with g | g
          ·
            exact R5 c c152_172.out (by omega) (by omega) hf hst
          ·
            obtain rfl : d = 145 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 133 with g | g
            ·
              exact R4 c c152_173.out (by omega) (by omega) hf hst
            ·
              exact R4 c c152_174.out (by omega) (by omega) hf hst
theorem a_147 {A : Finset ℕ} (c : Ctx A 159 cb) (hst : St A 6 147 (fcommon Fb152 (Nat.pow 2 147))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 122 ≤ d := h1
  rcases Nat.lt_or_ge d 137 with g | g
  ·
    rcases Nat.lt_or_ge d 132 with g | g
    ·
      rcases Nat.lt_or_ge d 128 with g | g
      ·
        rcases Nat.lt_or_ge d 126 with g | g
        ·
          exact R5 c c152_175.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_176.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 130 with g | g
        ·
          exact R5 c c152_177.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_178.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 134 with g | g
      ·
        rcases Nat.lt_or_ge d 133 with g | g
        ·
          exact R5 c c152_179.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_180.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 135 with g | g
        ·
          exact R5 c c152_181.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 136 with g | g
          ·
            exact R5 c c152_182.out (by omega) (by omega) hf hst
          ·
            exact R5 c c152_183.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 142 with g | g
    ·
      rcases Nat.lt_or_ge d 139 with g | g
      ·
        rcases Nat.lt_or_ge d 138 with g | g
        ·
          exact R5 c c152_184.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_185.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 141 with g | g
        ·
          exact R5 c c152_186.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_187.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 144 with g | g
      ·
        rcases Nat.lt_or_ge d 143 with g | g
        ·
          obtain rfl : d = 142 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 98 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 133 with g | g
          ·
            exact R4 c c152_188.out (by omega) (by omega) hf hst
          ·
            exact R4 c c152_189.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_190.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 145 with g | g
        ·
          exact R5 c c152_191.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 146 with g | g
          ·
            obtain rfl : d = 145 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 132 with g | g
            ·
              exact R4 c c152_192.out (by omega) (by omega) hf hst
            ·
              exact R4 c c152_193.out (by omega) (by omega) hf hst
          ·
            obtain rfl : d = 146 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 144 with g | g
            ·
              exact R4 c c152_194.out (by omega) (by omega) hf hst
            ·
              exact R4 c c152_195.out (by omega) (by omega) hf hst
theorem a_148 {A : Finset ℕ} (c : Ctx A 159 cb) (hst : St A 6 148 (fcommon Fb152 (Nat.pow 2 148))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 122 ≤ d := h1
  rcases Nat.lt_or_ge d 138 with g | g
  ·
    rcases Nat.lt_or_ge d 132 with g | g
    ·
      rcases Nat.lt_or_ge d 128 with g | g
      ·
        rcases Nat.lt_or_ge d 125 with g | g
        ·
          exact R5 c c152_196.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_197.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 130 with g | g
        ·
          exact R5 c c152_198.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_199.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 135 with g | g
      ·
        rcases Nat.lt_or_ge d 134 with g | g
        ·
          exact R5 c c152_200.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_201.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 136 with g | g
        ·
          exact R5 c c152_202.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 137 with g | g
          ·
            exact R5 c c152_203.out (by omega) (by omega) hf hst
          ·
            obtain rfl : d = 137 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 134 with g | g
            ·
              exact R4 c c152_204.out (by omega) (by omega) hf hst
            ·
              exact R4 c c152_205.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 143 with g | g
    ·
      rcases Nat.lt_or_ge d 140 with g | g
      ·
        rcases Nat.lt_or_ge d 139 with g | g
        ·
          exact R5 c c152_206.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_207.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 142 with g | g
        ·
          exact R5 c c152_208.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_209.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 145 with g | g
      ·
        rcases Nat.lt_or_ge d 144 with g | g
        ·
          exact R5 c c152_210.out (by omega) (by omega) hf hst
        ·
          obtain rfl : d = 144 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 98 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 131 with g | g
          ·
            exact R4 c c152_211.out (by omega) (by omega) hf hst
          ·
            exact R4 c c152_212.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 146 with g | g
        ·
          obtain rfl : d = 145 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 98 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 132 with g | g
          ·
            exact R4 c c152_213.out (by omega) (by omega) hf hst
          ·
            exact R4 c c152_214.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 147 with g | g
          ·
            obtain rfl : d = 146 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 145 with g | g
            ·
              exact R4 c c152_215.out (by omega) (by omega) hf hst
            ·
              exact R4 c c152_216.out (by omega) (by omega) hf hst
          ·
            obtain rfl : d = 147 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 146 with g | g
            ·
              exact R4 c c152_217.out (by omega) (by omega) hf hst
            ·
              exact R4 c c152_218.out (by omega) (by omega) hf hst
theorem a_149 {A : Finset ℕ} (c : Ctx A 159 cb) (hst : St A 6 149 (fcommon Fb152 (Nat.pow 2 149))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 122 ≤ d := h1
  rcases Nat.lt_or_ge d 138 with g | g
  ·
    rcases Nat.lt_or_ge d 133 with g | g
    ·
      rcases Nat.lt_or_ge d 129 with g | g
      ·
        rcases Nat.lt_or_ge d 126 with g | g
        ·
          exact R5 c c152_219.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_220.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 131 with g | g
        ·
          exact R5 c c152_221.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_222.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 135 with g | g
      ·
        rcases Nat.lt_or_ge d 134 with g | g
        ·
          exact R5 c c152_223.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_224.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 136 with g | g
        ·
          exact R5 c c152_225.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 137 with g | g
          ·
            exact R5 c c152_226.out (by omega) (by omega) hf hst
          ·
            exact R5 c c152_227.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 144 with g | g
    ·
      rcases Nat.lt_or_ge d 140 with g | g
      ·
        rcases Nat.lt_or_ge d 139 with g | g
        ·
          exact R5 c c152_228.out (by omega) (by omega) hf hst
        ·
          obtain rfl : d = 139 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 98 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 134 with g | g
          ·
            exact R4 c c152_229.out (by omega) (by omega) hf hst
          ·
            exact R4 c c152_230.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 141 with g | g
        ·
          exact R5 c c152_231.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 143 with g | g
          ·
            exact R5 c c152_232.out (by omega) (by omega) hf hst
          ·
            exact R5 c c152_233.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 146 with g | g
      ·
        rcases Nat.lt_or_ge d 145 with g | g
        ·
          exact R5 c c152_234.out (by omega) (by omega) hf hst
        ·
          obtain rfl : d = 145 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 98 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 132 with g | g
          ·
            exact R4 c c152_235.out (by omega) (by omega) hf hst
          ·
            exact R4 c c152_236.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 147 with g | g
        ·
          obtain rfl : d = 146 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 98 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 133 with g | g
          ·
            exact R4 c c152_237.out (by omega) (by omega) hf hst
          ·
            exact R4 c c152_238.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 148 with g | g
          ·
            obtain rfl : d = 147 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 145 with g | g
            ·
              exact R4 c c152_239.out (by omega) (by omega) hf hst
            ·
              exact R4 c c152_240.out (by omega) (by omega) hf hst
          ·
            exact R5 c c152_241.out (by omega) (by omega) hf hst
theorem a_150 {A : Finset ℕ} (c : Ctx A 159 cb) (hst : St A 6 150 (fcommon Fb152 (Nat.pow 2 150))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 122 ≤ d := h1
  rcases Nat.lt_or_ge d 139 with g | g
  ·
    rcases Nat.lt_or_ge d 134 with g | g
    ·
      rcases Nat.lt_or_ge d 128 with g | g
      ·
        rcases Nat.lt_or_ge d 125 with g | g
        ·
          exact R5 c c152_242.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_243.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 130 with g | g
        ·
          exact R5 c c152_244.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 132 with g | g
          ·
            exact R5 c c152_245.out (by omega) (by omega) hf hst
          ·
            exact R5 c c152_246.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 136 with g | g
      ·
        rcases Nat.lt_or_ge d 135 with g | g
        ·
          exact R5 c c152_247.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_248.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 137 with g | g
        ·
          exact R5 c c152_249.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 138 with g | g
          ·
            exact R5 c c152_250.out (by omega) (by omega) hf hst
          ·
            exact R5 c c152_251.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 145 with g | g
    ·
      rcases Nat.lt_or_ge d 141 with g | g
      ·
        rcases Nat.lt_or_ge d 140 with g | g
        ·
          exact R5 c c152_252.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_253.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 142 with g | g
        ·
          obtain rfl : d = 141 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 98 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 130 with g | g
          ·
            exact R4 c c152_254.out (by omega) (by omega) hf hst
          ·
            exact R4 c c152_255.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 144 with g | g
          ·
            exact R5 c c152_256.out (by omega) (by omega) hf hst
          ·
            exact R5 c c152_257.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 147 with g | g
      ·
        rcases Nat.lt_or_ge d 146 with g | g
        ·
          obtain rfl : d = 145 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 98 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 132 with g | g
          ·
            exact R4 c c152_258.out (by omega) (by omega) hf hst
          ·
            exact R4 c c152_259.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_260.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 148 with g | g
        ·
          exact R5 c c152_261.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 149 with g | g
          ·
            obtain rfl : d = 148 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 132 with g | g
            ·
              exact R4 c c152_262.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge x5 145 with g | g
              ·
                exact R4 c c152_263.out (by omega) (by omega) hf hst
              ·
                exact R4 c c152_264.out (by omega) (by omega) hf hst
          ·
            obtain rfl : d = 149 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 148 with g | g
            ·
              exact R4 c c152_265.out (by omega) (by omega) hf hst
            ·
              exact R4 c c152_266.out (by omega) (by omega) hf hst
theorem a_151 {A : Finset ℕ} (c : Ctx A 159 cb) (hst : St A 6 151 (fcommon Fb152 (Nat.pow 2 151))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 122 ≤ d := h1
  rcases Nat.lt_or_ge d 140 with g | g
  ·
    rcases Nat.lt_or_ge d 134 with g | g
    ·
      rcases Nat.lt_or_ge d 128 with g | g
      ·
        rcases Nat.lt_or_ge d 125 with g | g
        ·
          exact R5 c c152_267.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_268.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 130 with g | g
        ·
          exact R5 c c152_269.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 132 with g | g
          ·
            exact R5 c c152_270.out (by omega) (by omega) hf hst
          ·
            exact R5 c c152_271.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 137 with g | g
      ·
        rcases Nat.lt_or_ge d 136 with g | g
        ·
          exact R5 c c152_272.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_273.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 138 with g | g
        ·
          exact R5 c c152_274.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 139 with g | g
          ·
            exact R5 c c152_275.out (by omega) (by omega) hf hst
          ·
            exact R5 c c152_276.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 145 with g | g
    ·
      rcases Nat.lt_or_ge d 142 with g | g
      ·
        rcases Nat.lt_or_ge d 141 with g | g
        ·
          exact R5 c c152_277.out (by omega) (by omega) hf hst
        ·
          exact R5 c c152_278.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 143 with g | g
        ·
          exact R5 c c152_279.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 144 with g | g
          ·
            obtain rfl : d = 143 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 133 with g | g
            ·
              exact R4 c c152_280.out (by omega) (by omega) hf hst
            ·
              exact R4 c c152_281.out (by omega) (by omega) hf hst
          ·
            exact R5 c c152_282.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 148 with g | g
      ·
        rcases Nat.lt_or_ge d 146 with g | g
        ·
          obtain rfl : d = 145 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 98 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 132 with g | g
          ·
            exact R4 c c152_283.out (by omega) (by omega) hf hst
          ·
            exact R4 c c152_284.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 147 with g | g
          ·
            exact R5 c c152_285.out (by omega) (by omega) hf hst
          ·
            exact R5 c c152_286.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 149 with g | g
        ·
          obtain rfl : d = 148 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 98 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 143 with g | g
          ·
            exact R4 c c152_287.out (by omega) (by omega) hf hst
          ·
            exact R4 c c152_288.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 150 with g | g
          ·
            obtain rfl : d = 149 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 147 with g | g
            ·
              exact R4 c c152_289.out (by omega) (by omega) hf hst
            ·
              exact R4 c c152_290.out (by omega) (by omega) hf hst
          ·
            obtain rfl : d = 150 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 134 with g | g
            ·
              exact R4 c c152_291.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge x5 147 with g | g
              ·
                exact R4 c c152_292.out (by omega) (by omega) hf hst
              ·
                exact R4 c c152_293.out (by omega) (by omega) hf hst

theorem reject {A : Finset ℕ} (c : Ctx A 159 cb) (hst : St A 7 152 Fb152) : False := by
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 132 ≤ a := h1
  rcases Nat.lt_or_ge a 142 with g | g
  ·
    rcases Nat.lt_or_ge a 137 with g | g
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        rcases Nat.lt_or_ge a 133 with g | g
        ·
          obtain rfl : a = 132 := by omega
          exact a_132 c hst
        ·
          obtain rfl : a = 133 := by omega
          exact a_133 c hst
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          obtain rfl : a = 134 := by omega
          exact a_134 c hst
        ·
          rcases Nat.lt_or_ge a 136 with g | g
          ·
            obtain rfl : a = 135 := by omega
            exact a_135 c hst
          ·
            obtain rfl : a = 136 := by omega
            exact a_136 c hst
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          obtain rfl : a = 137 := by omega
          exact a_137 c hst
        ·
          obtain rfl : a = 138 := by omega
          exact a_138 c hst
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          obtain rfl : a = 139 := by omega
          exact a_139 c hst
        ·
          rcases Nat.lt_or_ge a 141 with g | g
          ·
            obtain rfl : a = 140 := by omega
            exact a_140 c hst
          ·
            obtain rfl : a = 141 := by omega
            exact a_141 c hst
  ·
    rcases Nat.lt_or_ge a 147 with g | g
    ·
      rcases Nat.lt_or_ge a 144 with g | g
      ·
        rcases Nat.lt_or_ge a 143 with g | g
        ·
          obtain rfl : a = 142 := by omega
          exact a_142 c hst
        ·
          obtain rfl : a = 143 := by omega
          exact a_143 c hst
      ·
        rcases Nat.lt_or_ge a 145 with g | g
        ·
          obtain rfl : a = 144 := by omega
          exact a_144 c hst
        ·
          rcases Nat.lt_or_ge a 146 with g | g
          ·
            obtain rfl : a = 145 := by omega
            exact a_145 c hst
          ·
            obtain rfl : a = 146 := by omega
            exact a_146 c hst
    ·
      rcases Nat.lt_or_ge a 149 with g | g
      ·
        rcases Nat.lt_or_ge a 148 with g | g
        ·
          obtain rfl : a = 147 := by omega
          exact a_147 c hst
        ·
          obtain rfl : a = 148 := by omega
          exact a_148 c hst
      ·
        rcases Nat.lt_or_ge a 150 with g | g
        ·
          obtain rfl : a = 149 := by omega
          exact a_149 c hst
        ·
          rcases Nat.lt_or_ge a 151 with g | g
          ·
            obtain rfl : a = 150 := by omega
            exact a_150 c hst
          ·
            obtain rfl : a = 151 := by omega
            exact a_151 c hst

theorem slice (A : Finset ℕ) (hA : A ⊆ Icc 1 159) (hN : 159 ∈ A) (hbA : 152 ∈ A) (hle : ∀ y ∈ A.erase 159, y ≤ 152) (hcard : A.card = 9) : ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_gap (by decide) (by decide) cut_le St0.verified cert cb_le_N (le_refl _) (fun _ c hst => reject c hst) A hA hN hbA hle hcard
end B152

namespace B153

def cut : ℕ → ℕ | 1 => 0 | 2 => 173 | 3 => 212 | 4 => 181 | 5 => 191 | 6 => 184 | 7 => 195 | _ => 0
def cb : ℕ → ℕ | 1 => 0 | 2 => 24 | 3 => 42 | 4 => 73 | 5 => 96 | 6 => 121 | 7 => 132 | 8 => 153 | _ => 0
theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cut r ≤ 512 := by interval_cases r <;> decide
theorem cb_le_N (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cb r ≤ 159 := by interval_cases r <;> decide
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
theorem cert (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cb r ≤ bellGap 8 (159 - 153) (cut r) 153 (certified St0.stages r (8 - r)) := by
  interval_cases r
  · exact Nat.zero_le _
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

noncomputable def K1 := k1 (Nat.pow 2 0)
noncomputable def K2 := k2 (Nat.pow 2 0) (Nat.pow 2 24)
noncomputable def K3 := k3 (Nat.pow 2 0) (Nat.pow 2 24) (Nat.pow 2 42)
noncomputable def K4 := k4 (Nat.pow 2 0) (Nat.pow 2 24) (Nat.pow 2 42) (Nat.pow 2 73)
noncomputable def K5 := k5 (Nat.pow 2 0) (Nat.pow 2 24) (Nat.pow 2 42) (Nat.pow 2 73) (Nat.pow 2 96)
noncomputable def K6 := k6 (Nat.pow 2 0) (Nat.pow 2 24) (Nat.pow 2 42) (Nat.pow 2 73) (Nat.pow 2 96) (Nat.pow 2 121)

theorem comp2 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 2 K2 := by have h := k2_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 24 from rfl] at h; exact h
theorem R2 {A : Finset ℕ} (c : Ctx A 159 cb) {lo hi a F : ℕ} (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false) (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true) (hst : St A 2 a (fcommon F (Nat.pow 2 a))) : False := Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))
theorem comp3 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 3 K3 := by have h := k3_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 24 from rfl, show cb 3 = 42 from rfl] at h; exact h
theorem R3 {A : Finset ℕ} (c : Ctx A 159 cb) {lo hi a F : ℕ} (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false) (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true) (hst : St A 3 a (fcommon F (Nat.pow 2 a))) : False := Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))
theorem comp4 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 4 K4 := by have h := k4_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 24 from rfl, show cb 3 = 42 from rfl, show cb 4 = 73 from rfl] at h; exact h
theorem R4 {A : Finset ℕ} (c : Ctx A 159 cb) {lo hi a F : ℕ} (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false) (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true) (hst : St A 4 a (fcommon F (Nat.pow 2 a))) : False := Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))
theorem comp5 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 5 K5 := by have h := k5_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 24 from rfl, show cb 3 = 42 from rfl, show cb 4 = 73 from rfl, show cb 5 = 96 from rfl] at h; exact h
theorem R5 {A : Finset ℕ} (c : Ctx A 159 cb) {lo hi a F : ℕ} (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false) (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true) (hst : St A 5 a (fcommon F (Nat.pow 2 a))) : False := Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))
theorem comp6 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 6 K6 := by have h := k6_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 24 from rfl, show cb 3 = 42 from rfl, show cb 4 = 73 from rfl, show cb 5 = 96 from rfl, show cb 6 = 121 from rfl] at h; exact h

abbrev Fb153 : Nat := fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 153)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_0 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 125) (fcommon Fb153 (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_1 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 129) (fcommon Fb153 (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_2 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon Fb153 (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_3 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon Fb153 (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_4 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 124) (fcommon Fb153 (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_5 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 128) (fcommon Fb153 (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_6 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon Fb153 (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_7 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon Fb153 (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_8 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon Fb153 (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_9 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 124) (fcommon Fb153 (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_10 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 127) (fcommon Fb153 (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_11 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 130) (fcommon Fb153 (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_12 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon Fb153 (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_13 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon Fb153 (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_14 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 124) (fcommon Fb153 (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_15 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 127) (fcommon Fb153 (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_16 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 130) (fcommon Fb153 (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_17 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon Fb153 (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_18 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon Fb153 (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_19 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon Fb153 (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_20 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 124) (fcommon Fb153 (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_21 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon Fb153 (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_22 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon Fb153 (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_23 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon Fb153 (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_24 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon Fb153 (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_25 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon Fb153 (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_26 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon Fb153 (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_27 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon Fb153 (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_28 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 124) (fcommon Fb153 (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_29 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 127) (fcommon Fb153 (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_30 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon Fb153 (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_31 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 132) (fcommon Fb153 (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_32 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon Fb153 (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_33 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon Fb153 (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_34 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon Fb153 (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_35 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon Fb153 (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_36 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 124) (fcommon Fb153 (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_37 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 127) (fcommon Fb153 (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_38 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon Fb153 (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_39 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon Fb153 (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_40 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 134) (fcommon Fb153 (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_41 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon Fb153 (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_42 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon Fb153 (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_43 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon Fb153 (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_44 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon Fb153 (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_45 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 125) (fcommon Fb153 (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_46 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 127) (fcommon Fb153 (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_47 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon Fb153 (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_48 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon Fb153 (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_49 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 134) (fcommon Fb153 (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_50 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon Fb153 (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_51 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon Fb153 (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_52 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon Fb153 (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_53 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon Fb153 (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_54 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon Fb153 (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_55 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 124) (fcommon Fb153 (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_56 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 127) (fcommon Fb153 (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_57 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon Fb153 (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_58 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon Fb153 (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_59 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon Fb153 (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_60 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon Fb153 (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_61 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon Fb153 (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_62 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon Fb153 (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_63 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon Fb153 (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_64 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon Fb153 (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_65 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon Fb153 (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_66 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon Fb153 (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_67 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 125) (fcommon Fb153 (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_68 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 128) (fcommon Fb153 (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_69 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon Fb153 (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_70 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon Fb153 (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_71 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon Fb153 (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_72 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon Fb153 (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_73 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon Fb153 (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_74 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon Fb153 (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_75 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon Fb153 (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_76 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon Fb153 (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_77 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon Fb153 (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_78 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 125) (fcommon Fb153 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_79 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 127) (fcommon Fb153 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_80 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon Fb153 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_81 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon Fb153 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_82 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon Fb153 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_83 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon Fb153 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_84 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon Fb153 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_85 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon Fb153 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_86 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 137) (fcommon Fb153 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_87 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon Fb153 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_88 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon Fb153 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_89 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon Fb153 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_90 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon Fb153 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_91 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon Fb153 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_92 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 125) (fcommon Fb153 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_93 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 127) (fcommon Fb153 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_94 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon Fb153 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_95 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon Fb153 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_96 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon Fb153 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_97 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon Fb153 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_98 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon Fb153 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_99 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon Fb153 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_100 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon Fb153 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_101 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon Fb153 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_102 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon Fb153 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_103 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon Fb153 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_104 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon Fb153 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_105 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon Fb153 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_106 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 125) (fcommon Fb153 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_107 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 128) (fcommon Fb153 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_108 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon Fb153 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_109 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon Fb153 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_110 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon Fb153 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_111 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon Fb153 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_112 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon Fb153 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_113 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon Fb153 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_114 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 139) (fcommon Fb153 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_115 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon Fb153 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_116 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon Fb153 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_117 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon Fb153 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_118 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon Fb153 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_119 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon Fb153 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_120 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 125) (fcommon Fb153 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_121 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 128) (fcommon Fb153 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_122 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon Fb153 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_123 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon Fb153 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_124 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon Fb153 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_125 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon Fb153 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_126 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon Fb153 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_127 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon Fb153 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_128 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon Fb153 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_129 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon Fb153 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_130 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon Fb153 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_131 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon Fb153 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_132 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon Fb153 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_133 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon Fb153 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_134 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon Fb153 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_135 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon Fb153 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_136 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon Fb153 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_137 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 125) (fcommon Fb153 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_138 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 128) (fcommon Fb153 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_139 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon Fb153 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_140 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon Fb153 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_141 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon Fb153 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_142 : Holds (levelK K4 (Nat.pow 2 96) (Nat.pow 2 132) (fcommon (fcommon Fb153 (Nat.pow 2 146)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_143 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon Fb153 (Nat.pow 2 146)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_144 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon Fb153 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_145 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon Fb153 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_146 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon Fb153 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_147 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon Fb153 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_148 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon Fb153 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_149 : Holds (levelK K4 (Nat.pow 2 96) (Nat.pow 2 134) (fcommon (fcommon Fb153 (Nat.pow 2 146)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_150 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 139) (fcommon (fcommon Fb153 (Nat.pow 2 146)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_151 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 142) (fcommon Fb153 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_152 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon Fb153 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_153 : Holds (levelK K4 (Nat.pow 2 96) (Nat.pow 2 142) (fcommon (fcommon Fb153 (Nat.pow 2 146)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_154 : Holds (levelK K4 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon Fb153 (Nat.pow 2 146)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_155 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon Fb153 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_156 : Holds (levelK K4 (Nat.pow 2 96) (Nat.pow 2 144) (fcommon (fcommon Fb153 (Nat.pow 2 146)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_157 : Holds (levelK K4 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon Fb153 (Nat.pow 2 146)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_158 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 123) (fcommon Fb153 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_159 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 125) (fcommon Fb153 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_160 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 127) (fcommon Fb153 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_161 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon Fb153 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_162 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon Fb153 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_163 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon Fb153 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_164 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon Fb153 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_165 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon Fb153 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_166 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon Fb153 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_167 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon Fb153 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_168 : Holds (levelK K4 (Nat.pow 2 96) (Nat.pow 2 131) (fcommon (fcommon Fb153 (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_169 : Holds (levelK K4 (Nat.pow 2 131) (Nat.pow 2 134) (fcommon (fcommon Fb153 (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_170 : Holds (levelK K4 (Nat.pow 2 96) (Nat.pow 2 126) (fcommon (fcommon Fb153 (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_171 : Holds (levelK K4 (Nat.pow 2 126) (Nat.pow 2 135) (fcommon (fcommon Fb153 (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_172 : Holds (levelK K4 (Nat.pow 2 96) (Nat.pow 2 131) (fcommon (fcommon Fb153 (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_173 : Holds (levelK K4 (Nat.pow 2 131) (Nat.pow 2 136) (fcommon (fcommon Fb153 (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_174 : Holds (levelK K4 (Nat.pow 2 96) (Nat.pow 2 136) (fcommon (fcommon Fb153 (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_175 : Holds (levelK K4 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon Fb153 (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_176 : Holds (levelK K4 (Nat.pow 2 96) (Nat.pow 2 136) (fcommon (fcommon Fb153 (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_177 : Holds (levelK K4 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon Fb153 (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_178 : Holds (levelK K4 (Nat.pow 2 96) (Nat.pow 2 136) (fcommon (fcommon Fb153 (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_179 : Holds (levelK K4 (Nat.pow 2 136) (Nat.pow 2 139) (fcommon (fcommon Fb153 (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_180 : Holds (levelK K4 (Nat.pow 2 96) (Nat.pow 2 132) (fcommon (fcommon Fb153 (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_181 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 140) (fcommon (fcommon Fb153 (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_182 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon Fb153 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_183 : Holds (levelK K4 (Nat.pow 2 96) (Nat.pow 2 133) (fcommon (fcommon Fb153 (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_184 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 142) (fcommon (fcommon Fb153 (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_185 : Holds (levelK K4 (Nat.pow 2 96) (Nat.pow 2 136) (fcommon (fcommon Fb153 (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_186 : Holds (levelK K4 (Nat.pow 2 136) (Nat.pow 2 143) (fcommon (fcommon Fb153 (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_187 : Holds (levelK K4 (Nat.pow 2 96) (Nat.pow 2 135) (fcommon (fcommon Fb153 (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_188 : Holds (levelK K4 (Nat.pow 2 135) (Nat.pow 2 144) (fcommon (fcommon Fb153 (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_189 : Holds (levelK K4 (Nat.pow 2 96) (Nat.pow 2 137) (fcommon (fcommon Fb153 (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_190 : Holds (levelK K4 (Nat.pow 2 137) (Nat.pow 2 145) (fcommon (fcommon Fb153 (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_191 : Holds (levelK K4 (Nat.pow 2 96) (Nat.pow 2 133) (fcommon (fcommon Fb153 (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_192 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 146) (fcommon (fcommon Fb153 (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_193 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 124) (fcommon Fb153 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_194 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 127) (fcommon Fb153 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_195 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon Fb153 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_196 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon Fb153 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_197 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon Fb153 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_198 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon Fb153 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_199 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon Fb153 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_200 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon Fb153 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_201 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon Fb153 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_202 : Holds (levelK K4 (Nat.pow 2 96) (Nat.pow 2 134) (fcommon (fcommon Fb153 (Nat.pow 2 148)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_203 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 137) (fcommon (fcommon Fb153 (Nat.pow 2 148)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_204 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon Fb153 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_205 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon Fb153 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_206 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon Fb153 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_207 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 143) (fcommon Fb153 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_208 : Holds (levelK K4 (Nat.pow 2 96) (Nat.pow 2 131) (fcommon (fcommon Fb153 (Nat.pow 2 148)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_209 : Holds (levelK K4 (Nat.pow 2 131) (Nat.pow 2 143) (fcommon (fcommon Fb153 (Nat.pow 2 148)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_210 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon Fb153 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_211 : Holds (levelK K4 (Nat.pow 2 96) (Nat.pow 2 143) (fcommon (fcommon Fb153 (Nat.pow 2 148)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_212 : Holds (levelK K4 (Nat.pow 2 143) (Nat.pow 2 145) (fcommon (fcommon Fb153 (Nat.pow 2 148)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_213 : Holds (levelK K4 (Nat.pow 2 96) (Nat.pow 2 144) (fcommon (fcommon Fb153 (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_214 : Holds (levelK K4 (Nat.pow 2 144) (Nat.pow 2 146) (fcommon (fcommon Fb153 (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_215 : Holds (levelK K4 (Nat.pow 2 96) (Nat.pow 2 133) (fcommon (fcommon Fb153 (Nat.pow 2 148)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_216 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 146) (fcommon (fcommon Fb153 (Nat.pow 2 148)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_217 : Holds (levelK K4 (Nat.pow 2 146) (Nat.pow 2 147) (fcommon (fcommon Fb153 (Nat.pow 2 148)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_218 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 125) (fcommon Fb153 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_219 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 128) (fcommon Fb153 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_220 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon Fb153 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_221 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon Fb153 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_222 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon Fb153 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_223 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon Fb153 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_224 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon Fb153 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_225 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon Fb153 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_226 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon Fb153 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_227 : Holds (levelK K4 (Nat.pow 2 96) (Nat.pow 2 137) (fcommon (fcommon Fb153 (Nat.pow 2 149)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_228 : Holds (levelK K4 (Nat.pow 2 137) (Nat.pow 2 139) (fcommon (fcommon Fb153 (Nat.pow 2 149)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_229 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon Fb153 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_230 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon Fb153 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_231 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 144) (fcommon Fb153 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_232 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon Fb153 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_233 : Holds (levelK K4 (Nat.pow 2 96) (Nat.pow 2 137) (fcommon (fcommon Fb153 (Nat.pow 2 149)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_234 : Holds (levelK K4 (Nat.pow 2 137) (Nat.pow 2 145) (fcommon (fcommon Fb153 (Nat.pow 2 149)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_235 : Holds (levelK K4 (Nat.pow 2 96) (Nat.pow 2 139) (fcommon (fcommon Fb153 (Nat.pow 2 149)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_236 : Holds (levelK K4 (Nat.pow 2 139) (Nat.pow 2 146) (fcommon (fcommon Fb153 (Nat.pow 2 149)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_237 : Holds (levelK K4 (Nat.pow 2 96) (Nat.pow 2 140) (fcommon (fcommon Fb153 (Nat.pow 2 149)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_238 : Holds (levelK K4 (Nat.pow 2 140) (Nat.pow 2 147) (fcommon (fcommon Fb153 (Nat.pow 2 149)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_239 : Holds (levelK K4 (Nat.pow 2 96) (Nat.pow 2 141) (fcommon (fcommon Fb153 (Nat.pow 2 149)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_240 : Holds (levelK K4 (Nat.pow 2 141) (Nat.pow 2 148) (fcommon (fcommon Fb153 (Nat.pow 2 149)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_241 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 125) (fcommon Fb153 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_242 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 128) (fcommon Fb153 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_243 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon Fb153 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_244 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon Fb153 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_245 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon Fb153 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_246 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon Fb153 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_247 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon Fb153 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_248 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon Fb153 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_249 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon Fb153 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_250 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon Fb153 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_251 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon Fb153 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_252 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon Fb153 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_253 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon Fb153 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_254 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 145) (fcommon Fb153 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_255 : Holds (levelK K5 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon Fb153 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_256 : Holds (levelK K5 (Nat.pow 2 146) (Nat.pow 2 147) (fcommon Fb153 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_257 : Holds (levelK K4 (Nat.pow 2 96) (Nat.pow 2 125) (fcommon (fcommon Fb153 (Nat.pow 2 150)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_258 : Holds (levelK K4 (Nat.pow 2 125) (Nat.pow 2 134) (fcommon (fcommon Fb153 (Nat.pow 2 150)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_259 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 140) (fcommon (fcommon Fb153 (Nat.pow 2 150)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_260 : Holds (levelK K4 (Nat.pow 2 140) (Nat.pow 2 147) (fcommon (fcommon Fb153 (Nat.pow 2 150)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_261 : Holds (levelK K4 (Nat.pow 2 96) (Nat.pow 2 147) (fcommon (fcommon Fb153 (Nat.pow 2 150)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_262 : Holds (levelK K4 (Nat.pow 2 147) (Nat.pow 2 148) (fcommon (fcommon Fb153 (Nat.pow 2 150)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_263 : Holds (levelK K4 (Nat.pow 2 96) (Nat.pow 2 147) (fcommon (fcommon Fb153 (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_264 : Holds (levelK K4 (Nat.pow 2 147) (Nat.pow 2 149) (fcommon (fcommon Fb153 (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_265 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 124) (fcommon Fb153 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_266 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 127) (fcommon Fb153 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_267 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon Fb153 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_268 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon Fb153 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_269 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon Fb153 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_270 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon Fb153 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_271 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon Fb153 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_272 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon Fb153 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_273 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon Fb153 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_274 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon Fb153 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_275 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon Fb153 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_276 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon Fb153 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_277 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon Fb153 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_278 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon Fb153 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_279 : Holds (levelK K4 (Nat.pow 2 96) (Nat.pow 2 133) (fcommon (fcommon Fb153 (Nat.pow 2 151)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_280 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 143) (fcommon (fcommon Fb153 (Nat.pow 2 151)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_281 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 146) (fcommon Fb153 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_282 : Holds (levelK K5 (Nat.pow 2 146) (Nat.pow 2 147) (fcommon Fb153 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_283 : Holds (levelK K4 (Nat.pow 2 96) (Nat.pow 2 143) (fcommon (fcommon Fb153 (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_284 : Holds (levelK K4 (Nat.pow 2 143) (Nat.pow 2 147) (fcommon (fcommon Fb153 (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_285 : Holds (levelK K4 (Nat.pow 2 96) (Nat.pow 2 141) (fcommon (fcommon Fb153 (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_286 : Holds (levelK K4 (Nat.pow 2 141) (Nat.pow 2 148) (fcommon (fcommon Fb153 (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_287 : Holds (levelK K4 (Nat.pow 2 96) (Nat.pow 2 136) (fcommon (fcommon Fb153 (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_288 : Holds (levelK K4 (Nat.pow 2 136) (Nat.pow 2 149) (fcommon (fcommon Fb153 (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_289 : Holds (levelK K4 (Nat.pow 2 96) (Nat.pow 2 149) (fcommon (fcommon Fb153 (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_290 : Holds (levelK K4 (Nat.pow 2 149) (Nat.pow 2 150) (fcommon (fcommon Fb153 (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_291 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 124) (fcommon Fb153 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_292 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 127) (fcommon Fb153 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_293 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon Fb153 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_294 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon Fb153 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_295 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon Fb153 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_296 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon Fb153 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_297 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon Fb153 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_298 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon Fb153 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_299 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon Fb153 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_300 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon Fb153 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_301 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon Fb153 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_302 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon Fb153 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_303 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon Fb153 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_304 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon Fb153 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_305 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon Fb153 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_306 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon Fb153 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_307 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon Fb153 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_308 : Holds (levelK K4 (Nat.pow 2 96) (Nat.pow 2 132) (fcommon (fcommon Fb153 (Nat.pow 2 152)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_309 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 145) (fcommon (fcommon Fb153 (Nat.pow 2 152)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_310 : Holds (levelK K5 (Nat.pow 2 146) (Nat.pow 2 147) (fcommon Fb153 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_311 : Holds (levelK K4 (Nat.pow 2 96) (Nat.pow 2 133) (fcommon (fcommon Fb153 (Nat.pow 2 152)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_312 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 145) (fcommon (fcommon Fb153 (Nat.pow 2 152)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_313 : Holds (levelK K4 (Nat.pow 2 145) (Nat.pow 2 147) (fcommon (fcommon Fb153 (Nat.pow 2 152)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_314 : Holds (levelK K5 (Nat.pow 2 148) (Nat.pow 2 149) (fcommon Fb153 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_315 : Holds (levelK K4 (Nat.pow 2 96) (Nat.pow 2 140) (fcommon (fcommon Fb153 (Nat.pow 2 152)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_316 : Holds (levelK K4 (Nat.pow 2 140) (Nat.pow 2 149) (fcommon (fcommon Fb153 (Nat.pow 2 152)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_317 : Holds (levelK K4 (Nat.pow 2 96) (Nat.pow 2 148) (fcommon (fcommon Fb153 (Nat.pow 2 152)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_318 : Holds (levelK K4 (Nat.pow 2 148) (Nat.pow 2 150) (fcommon (fcommon Fb153 (Nat.pow 2 152)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_319 : Holds (levelK K4 (Nat.pow 2 96) (Nat.pow 2 132) (fcommon (fcommon Fb153 (Nat.pow 2 152)) (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_320 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 143) (fcommon (fcommon Fb153 (Nat.pow 2 152)) (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_321 : Holds (levelK K4 (Nat.pow 2 143) (Nat.pow 2 151) (fcommon (fcommon Fb153 (Nat.pow 2 152)) (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩

theorem a_132 {A : Finset ℕ} (c : Ctx A 159 cb) (hst : St A 6 132 (fcommon Fb153 (Nat.pow 2 132))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 121 ≤ d := h1
  rcases Nat.lt_or_ge d 129 with g | g
  ·
    rcases Nat.lt_or_ge d 125 with g | g
    ·
      exact R5 c c153_0.out (by omega) (by omega) hf hst
    ·
      exact R5 c c153_1.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 131 with g | g
    ·
      exact R5 c c153_2.out (by omega) (by omega) hf hst
    ·
      exact R5 c c153_3.out (by omega) (by omega) hf hst
theorem a_133 {A : Finset ℕ} (c : Ctx A 159 cb) (hst : St A 6 133 (fcommon Fb153 (Nat.pow 2 133))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 121 ≤ d := h1
  rcases Nat.lt_or_ge d 128 with g | g
  ·
    rcases Nat.lt_or_ge d 124 with g | g
    ·
      exact R5 c c153_4.out (by omega) (by omega) hf hst
    ·
      exact R5 c c153_5.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 130 with g | g
    ·
      exact R5 c c153_6.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 132 with g | g
      ·
        exact R5 c c153_7.out (by omega) (by omega) hf hst
      ·
        exact R5 c c153_8.out (by omega) (by omega) hf hst
theorem a_134 {A : Finset ℕ} (c : Ctx A 159 cb) (hst : St A 6 134 (fcommon Fb153 (Nat.pow 2 134))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 121 ≤ d := h1
  rcases Nat.lt_or_ge d 127 with g | g
  ·
    rcases Nat.lt_or_ge d 124 with g | g
    ·
      exact R5 c c153_9.out (by omega) (by omega) hf hst
    ·
      exact R5 c c153_10.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 130 with g | g
    ·
      exact R5 c c153_11.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 132 with g | g
      ·
        exact R5 c c153_12.out (by omega) (by omega) hf hst
      ·
        exact R5 c c153_13.out (by omega) (by omega) hf hst
theorem a_135 {A : Finset ℕ} (c : Ctx A 159 cb) (hst : St A 6 135 (fcommon Fb153 (Nat.pow 2 135))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 121 ≤ d := h1
  rcases Nat.lt_or_ge d 130 with g | g
  ·
    rcases Nat.lt_or_ge d 124 with g | g
    ·
      exact R5 c c153_14.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 127 with g | g
      ·
        exact R5 c c153_15.out (by omega) (by omega) hf hst
      ·
        exact R5 c c153_16.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 132 with g | g
    ·
      exact R5 c c153_17.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 134 with g | g
      ·
        exact R5 c c153_18.out (by omega) (by omega) hf hst
      ·
        exact R5 c c153_19.out (by omega) (by omega) hf hst
theorem a_136 {A : Finset ℕ} (c : Ctx A 159 cb) (hst : St A 6 136 (fcommon Fb153 (Nat.pow 2 136))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 121 ≤ d := h1
  rcases Nat.lt_or_ge d 131 with g | g
  ·
    rcases Nat.lt_or_ge d 126 with g | g
    ·
      rcases Nat.lt_or_ge d 124 with g | g
      ·
        exact R5 c c153_20.out (by omega) (by omega) hf hst
      ·
        exact R5 c c153_21.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 128 with g | g
      ·
        exact R5 c c153_22.out (by omega) (by omega) hf hst
      ·
        exact R5 c c153_23.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 134 with g | g
    ·
      rcases Nat.lt_or_ge d 133 with g | g
      ·
        exact R5 c c153_24.out (by omega) (by omega) hf hst
      ·
        exact R5 c c153_25.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 135 with g | g
      ·
        exact R5 c c153_26.out (by omega) (by omega) hf hst
      ·
        exact R5 c c153_27.out (by omega) (by omega) hf hst
theorem a_137 {A : Finset ℕ} (c : Ctx A 159 cb) (hst : St A 6 137 (fcommon Fb153 (Nat.pow 2 137))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 121 ≤ d := h1
  rcases Nat.lt_or_ge d 132 with g | g
  ·
    rcases Nat.lt_or_ge d 127 with g | g
    ·
      rcases Nat.lt_or_ge d 124 with g | g
      ·
        exact R5 c c153_28.out (by omega) (by omega) hf hst
      ·
        exact R5 c c153_29.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 129 with g | g
      ·
        exact R5 c c153_30.out (by omega) (by omega) hf hst
      ·
        exact R5 c c153_31.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 135 with g | g
    ·
      rcases Nat.lt_or_ge d 134 with g | g
      ·
        exact R5 c c153_32.out (by omega) (by omega) hf hst
      ·
        exact R5 c c153_33.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 136 with g | g
      ·
        exact R5 c c153_34.out (by omega) (by omega) hf hst
      ·
        exact R5 c c153_35.out (by omega) (by omega) hf hst
theorem a_138 {A : Finset ℕ} (c : Ctx A 159 cb) (hst : St A 6 138 (fcommon Fb153 (Nat.pow 2 138))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 121 ≤ d := h1
  rcases Nat.lt_or_ge d 131 with g | g
  ·
    rcases Nat.lt_or_ge d 127 with g | g
    ·
      rcases Nat.lt_or_ge d 124 with g | g
      ·
        exact R5 c c153_36.out (by omega) (by omega) hf hst
      ·
        exact R5 c c153_37.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 129 with g | g
      ·
        exact R5 c c153_38.out (by omega) (by omega) hf hst
      ·
        exact R5 c c153_39.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 135 with g | g
    ·
      rcases Nat.lt_or_ge d 134 with g | g
      ·
        exact R5 c c153_40.out (by omega) (by omega) hf hst
      ·
        exact R5 c c153_41.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 136 with g | g
      ·
        exact R5 c c153_42.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 137 with g | g
        ·
          exact R5 c c153_43.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_44.out (by omega) (by omega) hf hst
theorem a_139 {A : Finset ℕ} (c : Ctx A 159 cb) (hst : St A 6 139 (fcommon Fb153 (Nat.pow 2 139))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 121 ≤ d := h1
  rcases Nat.lt_or_ge d 134 with g | g
  ·
    rcases Nat.lt_or_ge d 127 with g | g
    ·
      rcases Nat.lt_or_ge d 125 with g | g
      ·
        exact R5 c c153_45.out (by omega) (by omega) hf hst
      ·
        exact R5 c c153_46.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 129 with g | g
      ·
        exact R5 c c153_47.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 131 with g | g
        ·
          exact R5 c c153_48.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_49.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 136 with g | g
    ·
      rcases Nat.lt_or_ge d 135 with g | g
      ·
        exact R5 c c153_50.out (by omega) (by omega) hf hst
      ·
        exact R5 c c153_51.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 137 with g | g
      ·
        exact R5 c c153_52.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 138 with g | g
        ·
          exact R5 c c153_53.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_54.out (by omega) (by omega) hf hst
theorem a_140 {A : Finset ℕ} (c : Ctx A 159 cb) (hst : St A 6 140 (fcommon Fb153 (Nat.pow 2 140))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 121 ≤ d := h1
  rcases Nat.lt_or_ge d 133 with g | g
  ·
    rcases Nat.lt_or_ge d 128 with g | g
    ·
      rcases Nat.lt_or_ge d 124 with g | g
      ·
        exact R5 c c153_55.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 127 with g | g
        ·
          exact R5 c c153_56.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_57.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 130 with g | g
      ·
        exact R5 c c153_58.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 132 with g | g
        ·
          exact R5 c c153_59.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_60.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 137 with g | g
    ·
      rcases Nat.lt_or_ge d 135 with g | g
      ·
        exact R5 c c153_61.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 136 with g | g
        ·
          exact R5 c c153_62.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_63.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 138 with g | g
      ·
        exact R5 c c153_64.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 139 with g | g
        ·
          exact R5 c c153_65.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_66.out (by omega) (by omega) hf hst
theorem a_141 {A : Finset ℕ} (c : Ctx A 159 cb) (hst : St A 6 141 (fcommon Fb153 (Nat.pow 2 141))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 121 ≤ d := h1
  rcases Nat.lt_or_ge d 134 with g | g
  ·
    rcases Nat.lt_or_ge d 128 with g | g
    ·
      rcases Nat.lt_or_ge d 125 with g | g
      ·
        exact R5 c c153_67.out (by omega) (by omega) hf hst
      ·
        exact R5 c c153_68.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 130 with g | g
      ·
        exact R5 c c153_69.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 132 with g | g
        ·
          exact R5 c c153_70.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_71.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 138 with g | g
    ·
      rcases Nat.lt_or_ge d 136 with g | g
      ·
        exact R5 c c153_72.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 137 with g | g
        ·
          exact R5 c c153_73.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_74.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 139 with g | g
      ·
        exact R5 c c153_75.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 140 with g | g
        ·
          exact R5 c c153_76.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_77.out (by omega) (by omega) hf hst
theorem a_142 {A : Finset ℕ} (c : Ctx A 159 cb) (hst : St A 6 142 (fcommon Fb153 (Nat.pow 2 142))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 121 ≤ d := h1
  rcases Nat.lt_or_ge d 134 with g | g
  ·
    rcases Nat.lt_or_ge d 129 with g | g
    ·
      rcases Nat.lt_or_ge d 125 with g | g
      ·
        exact R5 c c153_78.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 127 with g | g
        ·
          exact R5 c c153_79.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_80.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 132 with g | g
      ·
        rcases Nat.lt_or_ge d 131 with g | g
        ·
          exact R5 c c153_81.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_82.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 133 with g | g
        ·
          exact R5 c c153_83.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_84.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 138 with g | g
    ·
      rcases Nat.lt_or_ge d 135 with g | g
      ·
        exact R5 c c153_85.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 137 with g | g
        ·
          exact R5 c c153_86.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_87.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 140 with g | g
      ·
        rcases Nat.lt_or_ge d 139 with g | g
        ·
          exact R5 c c153_88.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_89.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 141 with g | g
        ·
          exact R5 c c153_90.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_91.out (by omega) (by omega) hf hst
theorem a_143 {A : Finset ℕ} (c : Ctx A 159 cb) (hst : St A 6 143 (fcommon Fb153 (Nat.pow 2 143))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 121 ≤ d := h1
  rcases Nat.lt_or_ge d 135 with g | g
  ·
    rcases Nat.lt_or_ge d 129 with g | g
    ·
      rcases Nat.lt_or_ge d 125 with g | g
      ·
        exact R5 c c153_92.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 127 with g | g
        ·
          exact R5 c c153_93.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_94.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 133 with g | g
      ·
        rcases Nat.lt_or_ge d 131 with g | g
        ·
          exact R5 c c153_95.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_96.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 134 with g | g
        ·
          exact R5 c c153_97.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_98.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 139 with g | g
    ·
      rcases Nat.lt_or_ge d 136 with g | g
      ·
        exact R5 c c153_99.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 138 with g | g
        ·
          exact R5 c c153_100.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_101.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 141 with g | g
      ·
        rcases Nat.lt_or_ge d 140 with g | g
        ·
          exact R5 c c153_102.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_103.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 142 with g | g
        ·
          exact R5 c c153_104.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_105.out (by omega) (by omega) hf hst
theorem a_144 {A : Finset ℕ} (c : Ctx A 159 cb) (hst : St A 6 144 (fcommon Fb153 (Nat.pow 2 144))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 121 ≤ d := h1
  rcases Nat.lt_or_ge d 136 with g | g
  ·
    rcases Nat.lt_or_ge d 130 with g | g
    ·
      rcases Nat.lt_or_ge d 125 with g | g
      ·
        exact R5 c c153_106.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 128 with g | g
        ·
          exact R5 c c153_107.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_108.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 134 with g | g
      ·
        rcases Nat.lt_or_ge d 132 with g | g
        ·
          exact R5 c c153_109.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_110.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 135 with g | g
        ·
          exact R5 c c153_111.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_112.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 140 with g | g
    ·
      rcases Nat.lt_or_ge d 137 with g | g
      ·
        exact R5 c c153_113.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 139 with g | g
        ·
          exact R5 c c153_114.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_115.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 142 with g | g
      ·
        rcases Nat.lt_or_ge d 141 with g | g
        ·
          exact R5 c c153_116.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_117.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 143 with g | g
        ·
          exact R5 c c153_118.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_119.out (by omega) (by omega) hf hst
theorem a_145 {A : Finset ℕ} (c : Ctx A 159 cb) (hst : St A 6 145 (fcommon Fb153 (Nat.pow 2 145))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 121 ≤ d := h1
  rcases Nat.lt_or_ge d 135 with g | g
  ·
    rcases Nat.lt_or_ge d 131 with g | g
    ·
      rcases Nat.lt_or_ge d 128 with g | g
      ·
        rcases Nat.lt_or_ge d 125 with g | g
        ·
          exact R5 c c153_120.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_121.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 130 with g | g
        ·
          exact R5 c c153_122.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_123.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 133 with g | g
      ·
        rcases Nat.lt_or_ge d 132 with g | g
        ·
          exact R5 c c153_124.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_125.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 134 with g | g
        ·
          exact R5 c c153_126.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_127.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 140 with g | g
    ·
      rcases Nat.lt_or_ge d 137 with g | g
      ·
        rcases Nat.lt_or_ge d 136 with g | g
        ·
          exact R5 c c153_128.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_129.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 138 with g | g
        ·
          exact R5 c c153_130.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_131.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 142 with g | g
      ·
        rcases Nat.lt_or_ge d 141 with g | g
        ·
          exact R5 c c153_132.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_133.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 143 with g | g
        ·
          exact R5 c c153_134.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 144 with g | g
          ·
            exact R5 c c153_135.out (by omega) (by omega) hf hst
          ·
            exact R5 c c153_136.out (by omega) (by omega) hf hst
theorem a_146 {A : Finset ℕ} (c : Ctx A 159 cb) (hst : St A 6 146 (fcommon Fb153 (Nat.pow 2 146))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 121 ≤ d := h1
  rcases Nat.lt_or_ge d 136 with g | g
  ·
    rcases Nat.lt_or_ge d 132 with g | g
    ·
      rcases Nat.lt_or_ge d 128 with g | g
      ·
        rcases Nat.lt_or_ge d 125 with g | g
        ·
          exact R5 c c153_137.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_138.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 130 with g | g
        ·
          exact R5 c c153_139.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_140.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 134 with g | g
      ·
        rcases Nat.lt_or_ge d 133 with g | g
        ·
          exact R5 c c153_141.out (by omega) (by omega) hf hst
        ·
          obtain rfl : d = 133 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 96 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 132 with g | g
          ·
            exact R4 c c153_142.out (by omega) (by omega) hf hst
          ·
            exact R4 c c153_143.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 135 with g | g
        ·
          exact R5 c c153_144.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_145.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 140 with g | g
    ·
      rcases Nat.lt_or_ge d 138 with g | g
      ·
        rcases Nat.lt_or_ge d 137 with g | g
        ·
          exact R5 c c153_146.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_147.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 139 with g | g
        ·
          exact R5 c c153_148.out (by omega) (by omega) hf hst
        ·
          obtain rfl : d = 139 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 96 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 134 with g | g
          ·
            exact R4 c c153_149.out (by omega) (by omega) hf hst
          ·
            exact R4 c c153_150.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 143 with g | g
      ·
        rcases Nat.lt_or_ge d 142 with g | g
        ·
          exact R5 c c153_151.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_152.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 144 with g | g
        ·
          obtain rfl : d = 143 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 96 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 142 with g | g
          ·
            exact R4 c c153_153.out (by omega) (by omega) hf hst
          ·
            exact R4 c c153_154.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 145 with g | g
          ·
            exact R5 c c153_155.out (by omega) (by omega) hf hst
          ·
            obtain rfl : d = 145 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 96 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 144 with g | g
            ·
              exact R4 c c153_156.out (by omega) (by omega) hf hst
            ·
              exact R4 c c153_157.out (by omega) (by omega) hf hst
theorem a_147 {A : Finset ℕ} (c : Ctx A 159 cb) (hst : St A 6 147 (fcommon Fb153 (Nat.pow 2 147))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 121 ≤ d := h1
  rcases Nat.lt_or_ge d 135 with g | g
  ·
    rcases Nat.lt_or_ge d 129 with g | g
    ·
      rcases Nat.lt_or_ge d 125 with g | g
      ·
        rcases Nat.lt_or_ge d 123 with g | g
        ·
          exact R5 c c153_158.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_159.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 127 with g | g
        ·
          exact R5 c c153_160.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 128 with g | g
          ·
            exact R5 c c153_161.out (by omega) (by omega) hf hst
          ·
            exact R5 c c153_162.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 132 with g | g
      ·
        rcases Nat.lt_or_ge d 130 with g | g
        ·
          exact R5 c c153_163.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 131 with g | g
          ·
            exact R5 c c153_164.out (by omega) (by omega) hf hst
          ·
            exact R5 c c153_165.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 133 with g | g
        ·
          exact R5 c c153_166.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 134 with g | g
          ·
            exact R5 c c153_167.out (by omega) (by omega) hf hst
          ·
            obtain rfl : d = 134 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 96 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 131 with g | g
            ·
              exact R4 c c153_168.out (by omega) (by omega) hf hst
            ·
              exact R4 c c153_169.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 141 with g | g
    ·
      rcases Nat.lt_or_ge d 138 with g | g
      ·
        rcases Nat.lt_or_ge d 136 with g | g
        ·
          obtain rfl : d = 135 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 96 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 126 with g | g
          ·
            exact R4 c c153_170.out (by omega) (by omega) hf hst
          ·
            exact R4 c c153_171.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 137 with g | g
          ·
            obtain rfl : d = 136 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 96 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 131 with g | g
            ·
              exact R4 c c153_172.out (by omega) (by omega) hf hst
            ·
              exact R4 c c153_173.out (by omega) (by omega) hf hst
          ·
            obtain rfl : d = 137 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 96 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 136 with g | g
            ·
              exact R4 c c153_174.out (by omega) (by omega) hf hst
            ·
              exact R4 c c153_175.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 139 with g | g
        ·
          obtain rfl : d = 138 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 96 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 136 with g | g
          ·
            exact R4 c c153_176.out (by omega) (by omega) hf hst
          ·
            exact R4 c c153_177.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 140 with g | g
          ·
            obtain rfl : d = 139 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 96 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 136 with g | g
            ·
              exact R4 c c153_178.out (by omega) (by omega) hf hst
            ·
              exact R4 c c153_179.out (by omega) (by omega) hf hst
          ·
            obtain rfl : d = 140 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 96 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 132 with g | g
            ·
              exact R4 c c153_180.out (by omega) (by omega) hf hst
            ·
              exact R4 c c153_181.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 144 with g | g
      ·
        rcases Nat.lt_or_ge d 142 with g | g
        ·
          exact R5 c c153_182.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 143 with g | g
          ·
            obtain rfl : d = 142 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 96 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 133 with g | g
            ·
              exact R4 c c153_183.out (by omega) (by omega) hf hst
            ·
              exact R4 c c153_184.out (by omega) (by omega) hf hst
          ·
            obtain rfl : d = 143 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 96 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 136 with g | g
            ·
              exact R4 c c153_185.out (by omega) (by omega) hf hst
            ·
              exact R4 c c153_186.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 145 with g | g
        ·
          obtain rfl : d = 144 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 96 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 135 with g | g
          ·
            exact R4 c c153_187.out (by omega) (by omega) hf hst
          ·
            exact R4 c c153_188.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 146 with g | g
          ·
            obtain rfl : d = 145 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 96 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 137 with g | g
            ·
              exact R4 c c153_189.out (by omega) (by omega) hf hst
            ·
              exact R4 c c153_190.out (by omega) (by omega) hf hst
          ·
            obtain rfl : d = 146 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 96 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 133 with g | g
            ·
              exact R4 c c153_191.out (by omega) (by omega) hf hst
            ·
              exact R4 c c153_192.out (by omega) (by omega) hf hst
theorem a_148 {A : Finset ℕ} (c : Ctx A 159 cb) (hst : St A 6 148 (fcommon Fb153 (Nat.pow 2 148))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 121 ≤ d := h1
  rcases Nat.lt_or_ge d 137 with g | g
  ·
    rcases Nat.lt_or_ge d 131 with g | g
    ·
      rcases Nat.lt_or_ge d 127 with g | g
      ·
        rcases Nat.lt_or_ge d 124 with g | g
        ·
          exact R5 c c153_193.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_194.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 129 with g | g
        ·
          exact R5 c c153_195.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_196.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 134 with g | g
      ·
        rcases Nat.lt_or_ge d 132 with g | g
        ·
          exact R5 c c153_197.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_198.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 135 with g | g
        ·
          exact R5 c c153_199.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 136 with g | g
          ·
            exact R5 c c153_200.out (by omega) (by omega) hf hst
          ·
            exact R5 c c153_201.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 143 with g | g
    ·
      rcases Nat.lt_or_ge d 139 with g | g
      ·
        rcases Nat.lt_or_ge d 138 with g | g
        ·
          obtain rfl : d = 137 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 96 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 134 with g | g
          ·
            exact R4 c c153_202.out (by omega) (by omega) hf hst
          ·
            exact R4 c c153_203.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_204.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 140 with g | g
        ·
          exact R5 c c153_205.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 141 with g | g
          ·
            exact R5 c c153_206.out (by omega) (by omega) hf hst
          ·
            exact R5 c c153_207.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 145 with g | g
      ·
        rcases Nat.lt_or_ge d 144 with g | g
        ·
          obtain rfl : d = 143 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 96 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 131 with g | g
          ·
            exact R4 c c153_208.out (by omega) (by omega) hf hst
          ·
            exact R4 c c153_209.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_210.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 146 with g | g
        ·
          obtain rfl : d = 145 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 96 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 143 with g | g
          ·
            exact R4 c c153_211.out (by omega) (by omega) hf hst
          ·
            exact R4 c c153_212.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 147 with g | g
          ·
            obtain rfl : d = 146 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 96 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 144 with g | g
            ·
              exact R4 c c153_213.out (by omega) (by omega) hf hst
            ·
              exact R4 c c153_214.out (by omega) (by omega) hf hst
          ·
            obtain rfl : d = 147 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 96 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 133 with g | g
            ·
              exact R4 c c153_215.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge x5 146 with g | g
              ·
                exact R4 c c153_216.out (by omega) (by omega) hf hst
              ·
                exact R4 c c153_217.out (by omega) (by omega) hf hst
theorem a_149 {A : Finset ℕ} (c : Ctx A 159 cb) (hst : St A 6 149 (fcommon Fb153 (Nat.pow 2 149))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 121 ≤ d := h1
  rcases Nat.lt_or_ge d 139 with g | g
  ·
    rcases Nat.lt_or_ge d 132 with g | g
    ·
      rcases Nat.lt_or_ge d 128 with g | g
      ·
        rcases Nat.lt_or_ge d 125 with g | g
        ·
          exact R5 c c153_218.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_219.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 130 with g | g
        ·
          exact R5 c c153_220.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_221.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 136 with g | g
      ·
        rcases Nat.lt_or_ge d 134 with g | g
        ·
          exact R5 c c153_222.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_223.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 137 with g | g
        ·
          exact R5 c c153_224.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 138 with g | g
          ·
            exact R5 c c153_225.out (by omega) (by omega) hf hst
          ·
            exact R5 c c153_226.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 144 with g | g
    ·
      rcases Nat.lt_or_ge d 141 with g | g
      ·
        rcases Nat.lt_or_ge d 140 with g | g
        ·
          obtain rfl : d = 139 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 96 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 137 with g | g
          ·
            exact R4 c c153_227.out (by omega) (by omega) hf hst
          ·
            exact R4 c c153_228.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_229.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 142 with g | g
        ·
          exact R5 c c153_230.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_231.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 146 with g | g
      ·
        rcases Nat.lt_or_ge d 145 with g | g
        ·
          exact R5 c c153_232.out (by omega) (by omega) hf hst
        ·
          obtain rfl : d = 145 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 96 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 137 with g | g
          ·
            exact R4 c c153_233.out (by omega) (by omega) hf hst
          ·
            exact R4 c c153_234.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 147 with g | g
        ·
          obtain rfl : d = 146 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 96 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 139 with g | g
          ·
            exact R4 c c153_235.out (by omega) (by omega) hf hst
          ·
            exact R4 c c153_236.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 148 with g | g
          ·
            obtain rfl : d = 147 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 96 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 140 with g | g
            ·
              exact R4 c c153_237.out (by omega) (by omega) hf hst
            ·
              exact R4 c c153_238.out (by omega) (by omega) hf hst
          ·
            obtain rfl : d = 148 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 96 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 141 with g | g
            ·
              exact R4 c c153_239.out (by omega) (by omega) hf hst
            ·
              exact R4 c c153_240.out (by omega) (by omega) hf hst
theorem a_150 {A : Finset ℕ} (c : Ctx A 159 cb) (hst : St A 6 150 (fcommon Fb153 (Nat.pow 2 150))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 121 ≤ d := h1
  rcases Nat.lt_or_ge d 139 with g | g
  ·
    rcases Nat.lt_or_ge d 133 with g | g
    ·
      rcases Nat.lt_or_ge d 128 with g | g
      ·
        rcases Nat.lt_or_ge d 125 with g | g
        ·
          exact R5 c c153_241.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_242.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 131 with g | g
        ·
          exact R5 c c153_243.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_244.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 136 with g | g
      ·
        rcases Nat.lt_or_ge d 135 with g | g
        ·
          exact R5 c c153_245.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_246.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 137 with g | g
        ·
          exact R5 c c153_247.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 138 with g | g
          ·
            exact R5 c c153_248.out (by omega) (by omega) hf hst
          ·
            exact R5 c c153_249.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 145 with g | g
    ·
      rcases Nat.lt_or_ge d 141 with g | g
      ·
        rcases Nat.lt_or_ge d 140 with g | g
        ·
          exact R5 c c153_250.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_251.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 142 with g | g
        ·
          exact R5 c c153_252.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 143 with g | g
          ·
            exact R5 c c153_253.out (by omega) (by omega) hf hst
          ·
            exact R5 c c153_254.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 147 with g | g
      ·
        rcases Nat.lt_or_ge d 146 with g | g
        ·
          exact R5 c c153_255.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_256.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 148 with g | g
        ·
          obtain rfl : d = 147 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 96 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 134 with g | g
          ·
            rcases Nat.lt_or_ge x5 125 with g | g
            ·
              exact R4 c c153_257.out (by omega) (by omega) hf hst
            ·
              exact R4 c c153_258.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge x5 140 with g | g
            ·
              exact R4 c c153_259.out (by omega) (by omega) hf hst
            ·
              exact R4 c c153_260.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 149 with g | g
          ·
            obtain rfl : d = 148 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 96 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 147 with g | g
            ·
              exact R4 c c153_261.out (by omega) (by omega) hf hst
            ·
              exact R4 c c153_262.out (by omega) (by omega) hf hst
          ·
            obtain rfl : d = 149 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 96 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 147 with g | g
            ·
              exact R4 c c153_263.out (by omega) (by omega) hf hst
            ·
              exact R4 c c153_264.out (by omega) (by omega) hf hst
theorem a_151 {A : Finset ℕ} (c : Ctx A 159 cb) (hst : St A 6 151 (fcommon Fb153 (Nat.pow 2 151))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 121 ≤ d := h1
  rcases Nat.lt_or_ge d 139 with g | g
  ·
    rcases Nat.lt_or_ge d 133 with g | g
    ·
      rcases Nat.lt_or_ge d 127 with g | g
      ·
        rcases Nat.lt_or_ge d 124 with g | g
        ·
          exact R5 c c153_265.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_266.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 129 with g | g
        ·
          exact R5 c c153_267.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 131 with g | g
          ·
            exact R5 c c153_268.out (by omega) (by omega) hf hst
          ·
            exact R5 c c153_269.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 136 with g | g
      ·
        rcases Nat.lt_or_ge d 135 with g | g
        ·
          exact R5 c c153_270.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_271.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 137 with g | g
        ·
          exact R5 c c153_272.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 138 with g | g
          ·
            exact R5 c c153_273.out (by omega) (by omega) hf hst
          ·
            exact R5 c c153_274.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 144 with g | g
    ·
      rcases Nat.lt_or_ge d 141 with g | g
      ·
        rcases Nat.lt_or_ge d 140 with g | g
        ·
          exact R5 c c153_275.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_276.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 142 with g | g
        ·
          exact R5 c c153_277.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 143 with g | g
          ·
            exact R5 c c153_278.out (by omega) (by omega) hf hst
          ·
            obtain rfl : d = 143 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 96 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 133 with g | g
            ·
              exact R4 c c153_279.out (by omega) (by omega) hf hst
            ·
              exact R4 c c153_280.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 148 with g | g
      ·
        rcases Nat.lt_or_ge d 146 with g | g
        ·
          exact R5 c c153_281.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 147 with g | g
          ·
            exact R5 c c153_282.out (by omega) (by omega) hf hst
          ·
            obtain rfl : d = 147 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 96 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 143 with g | g
            ·
              exact R4 c c153_283.out (by omega) (by omega) hf hst
            ·
              exact R4 c c153_284.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 149 with g | g
        ·
          obtain rfl : d = 148 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 96 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 141 with g | g
          ·
            exact R4 c c153_285.out (by omega) (by omega) hf hst
          ·
            exact R4 c c153_286.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 150 with g | g
          ·
            obtain rfl : d = 149 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 96 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 136 with g | g
            ·
              exact R4 c c153_287.out (by omega) (by omega) hf hst
            ·
              exact R4 c c153_288.out (by omega) (by omega) hf hst
          ·
            obtain rfl : d = 150 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 96 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 149 with g | g
            ·
              exact R4 c c153_289.out (by omega) (by omega) hf hst
            ·
              exact R4 c c153_290.out (by omega) (by omega) hf hst
theorem a_152 {A : Finset ℕ} (c : Ctx A 159 cb) (hst : St A 6 152 (fcommon Fb153 (Nat.pow 2 152))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 121 ≤ d := h1
  rcases Nat.lt_or_ge d 140 with g | g
  ·
    rcases Nat.lt_or_ge d 134 with g | g
    ·
      rcases Nat.lt_or_ge d 129 with g | g
      ·
        rcases Nat.lt_or_ge d 124 with g | g
        ·
          exact R5 c c153_291.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 127 with g | g
          ·
            exact R5 c c153_292.out (by omega) (by omega) hf hst
          ·
            exact R5 c c153_293.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 131 with g | g
        ·
          exact R5 c c153_294.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 133 with g | g
          ·
            exact R5 c c153_295.out (by omega) (by omega) hf hst
          ·
            exact R5 c c153_296.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 137 with g | g
      ·
        rcases Nat.lt_or_ge d 135 with g | g
        ·
          exact R5 c c153_297.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 136 with g | g
          ·
            exact R5 c c153_298.out (by omega) (by omega) hf hst
          ·
            exact R5 c c153_299.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 138 with g | g
        ·
          exact R5 c c153_300.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 139 with g | g
          ·
            exact R5 c c153_301.out (by omega) (by omega) hf hst
          ·
            exact R5 c c153_302.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 146 with g | g
    ·
      rcases Nat.lt_or_ge d 143 with g | g
      ·
        rcases Nat.lt_or_ge d 141 with g | g
        ·
          exact R5 c c153_303.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 142 with g | g
          ·
            exact R5 c c153_304.out (by omega) (by omega) hf hst
          ·
            exact R5 c c153_305.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 144 with g | g
        ·
          exact R5 c c153_306.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 145 with g | g
          ·
            exact R5 c c153_307.out (by omega) (by omega) hf hst
          ·
            obtain rfl : d = 145 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 96 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 132 with g | g
            ·
              exact R4 c c153_308.out (by omega) (by omega) hf hst
            ·
              exact R4 c c153_309.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 149 with g | g
      ·
        rcases Nat.lt_or_ge d 147 with g | g
        ·
          exact R5 c c153_310.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 148 with g | g
          ·
            obtain rfl : d = 147 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 96 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 133 with g | g
            ·
              exact R4 c c153_311.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge x5 145 with g | g
              ·
                exact R4 c c153_312.out (by omega) (by omega) hf hst
              ·
                exact R4 c c153_313.out (by omega) (by omega) hf hst
          ·
            exact R5 c c153_314.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 150 with g | g
        ·
          obtain rfl : d = 149 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 96 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 140 with g | g
          ·
            exact R4 c c153_315.out (by omega) (by omega) hf hst
          ·
            exact R4 c c153_316.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 151 with g | g
          ·
            obtain rfl : d = 150 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 96 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 148 with g | g
            ·
              exact R4 c c153_317.out (by omega) (by omega) hf hst
            ·
              exact R4 c c153_318.out (by omega) (by omega) hf hst
          ·
            obtain rfl : d = 151 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 96 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 132 with g | g
            ·
              exact R4 c c153_319.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge x5 143 with g | g
              ·
                exact R4 c c153_320.out (by omega) (by omega) hf hst
              ·
                exact R4 c c153_321.out (by omega) (by omega) hf hst

theorem reject {A : Finset ℕ} (c : Ctx A 159 cb) (hst : St A 7 153 Fb153) : False := by
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 132 ≤ a := h1
  rcases Nat.lt_or_ge a 142 with g | g
  ·
    rcases Nat.lt_or_ge a 137 with g | g
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        rcases Nat.lt_or_ge a 133 with g | g
        ·
          obtain rfl : a = 132 := by omega
          exact a_132 c hst
        ·
          obtain rfl : a = 133 := by omega
          exact a_133 c hst
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          obtain rfl : a = 134 := by omega
          exact a_134 c hst
        ·
          rcases Nat.lt_or_ge a 136 with g | g
          ·
            obtain rfl : a = 135 := by omega
            exact a_135 c hst
          ·
            obtain rfl : a = 136 := by omega
            exact a_136 c hst
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          obtain rfl : a = 137 := by omega
          exact a_137 c hst
        ·
          obtain rfl : a = 138 := by omega
          exact a_138 c hst
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          obtain rfl : a = 139 := by omega
          exact a_139 c hst
        ·
          rcases Nat.lt_or_ge a 141 with g | g
          ·
            obtain rfl : a = 140 := by omega
            exact a_140 c hst
          ·
            obtain rfl : a = 141 := by omega
            exact a_141 c hst
  ·
    rcases Nat.lt_or_ge a 147 with g | g
    ·
      rcases Nat.lt_or_ge a 144 with g | g
      ·
        rcases Nat.lt_or_ge a 143 with g | g
        ·
          obtain rfl : a = 142 := by omega
          exact a_142 c hst
        ·
          obtain rfl : a = 143 := by omega
          exact a_143 c hst
      ·
        rcases Nat.lt_or_ge a 145 with g | g
        ·
          obtain rfl : a = 144 := by omega
          exact a_144 c hst
        ·
          rcases Nat.lt_or_ge a 146 with g | g
          ·
            obtain rfl : a = 145 := by omega
            exact a_145 c hst
          ·
            obtain rfl : a = 146 := by omega
            exact a_146 c hst
    ·
      rcases Nat.lt_or_ge a 150 with g | g
      ·
        rcases Nat.lt_or_ge a 148 with g | g
        ·
          obtain rfl : a = 147 := by omega
          exact a_147 c hst
        ·
          rcases Nat.lt_or_ge a 149 with g | g
          ·
            obtain rfl : a = 148 := by omega
            exact a_148 c hst
          ·
            obtain rfl : a = 149 := by omega
            exact a_149 c hst
      ·
        rcases Nat.lt_or_ge a 151 with g | g
        ·
          obtain rfl : a = 150 := by omega
          exact a_150 c hst
        ·
          rcases Nat.lt_or_ge a 152 with g | g
          ·
            obtain rfl : a = 151 := by omega
            exact a_151 c hst
          ·
            obtain rfl : a = 152 := by omega
            exact a_152 c hst

theorem slice (A : Finset ℕ) (hA : A ⊆ Icc 1 159) (hN : 159 ∈ A) (hbA : 153 ∈ A) (hle : ∀ y ∈ A.erase 159, y ≤ 153) (hcard : A.card = 9) : ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_gap (by decide) (by decide) cut_le St0.verified cert cb_le_N (le_refl _) (fun _ c hst => reject c hst) A hA hN hbA hle hcard
end B153

end OMA.SumDistinct9

theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H3_R1.H2 := by
  intro A hA hN hex hle hcard _ _ _
  by_contra hno
  have hne : (A.erase 159).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hN, hcard]; decide)
  let b := (A.erase 159).max' hne
  have hb_er : b ∈ A.erase 159 := Finset.max'_mem _ hne
  have hbA : b ∈ A := Finset.mem_of_mem_erase hb_er
  have hmaxb : ∀ y ∈ A.erase 159, y ≤ b := fun y hy => Finset.le_max' _ y hy
  obtain ⟨y, hy, hylo⟩ := hex
  have hyb := hmaxb y hy
  have hb_le : b ≤ 153 := hle b hb_er
  have hb_ge : 152 ≤ b := by omega
  interval_cases b
  · exact hno (OMA.SumDistinct9.B152.slice A hA hN hbA hmaxb hcard)
  · exact hno (OMA.SumDistinct9.B153.slice A hA hN hbA hmaxb hcard)
