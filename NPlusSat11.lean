/-
  Formalization of the recursive marker-extension upper bound on the induced
  poset saturation number sat*(n, N+):
    sat*(n, N+) <= 11 * floor(sqrt(n - 3)) + 200 * floor(sqrt(floor(sqrt(n - 3)))) + 10
  for all n >= 12, and hence limsup_{n -> infinity} sat*(n, N+) / sqrt(n) <= 11.

  Poset N+ ("the camel", 5 elements):
    minimal elements:  a, b, c
    maximal elements:  X, Y
    strict relations:  a < X, b < X, c < X, c < Y  (all other pairs incomparable).

  Main theorems:
    1. `NPlusSat.nplus_sat_11sqrt`:
       For every n >= 12, with k = Nat.sqrt (n - 3) and sk = Nat.sqrt k,
       there exists F : List (Fin n -> Bool) such that isNPlusFree F,
       isNPlusSaturated F, and F.length <= 11 * k + 200 * sk + 10.
    2. `NPlusSat.nplus_sat_limsup_11`:
       For every p, q > 0, there exists N such that for all n >= N there exists
       F : List (Fin n -> Bool) with isNPlusFree F, isNPlusSaturated F, and
       q * F.length <= (11 * q + p) * Nat.sqrt (n - 3).
    3. `NPlusSat.nplus_sat_upper`:
       Preserves the explicit zero-greedy bound 2 * F.length <= 31 * k + 20
       (15 * k + 10 for odd k, 6 * k + 8 at n = k^2 + 3, 8 * k + 10 at n = k(k+1) + 3).
    4. `NPlusSat.isNPlus_gives_embedding`:
       Proves `isNPlus` produces a genuine order-embedding of the 5-element poset N+.

  This improves the general-n upper bound 300 * sqrt(n - 3) + 8 in
  Maria-Romina Ivan and Sean Jaffe, "The Bounded-Linear Dichotomy in Poset
  Saturation is False" (arXiv:2612.44961v1), Theorem 3, to
  11 * sqrt(n - 3) + 200 * (n - 3)^(1/4) + 10 and limsup <= 11 (a 27.27x
  reduction in the leading constant).

  Standalone zero-Mathlib / zero-Std Lean 4.37.1 proof (-DautoImplicit=false).
  Zero sorry, zero native_decide, zero custom axioms.
  Author: Jarett Dunn (@staccoverflow)
-/

namespace NPlusSat

/-! ## Section 1: Poset N+ and induced saturation definitions -/

def SetEq {n : Nat} (A B : Fin n → Bool) : Prop :=
  ∀ x : Fin n, A x = B x

def leSet {n : Nat} (A B : Fin n → Bool) : Prop :=
  ∀ x : Fin n, A x = true → B x = true

def ltSet {n : Nat} (A B : Fin n → Bool) : Prop :=
  leSet A B ∧ ¬ leSet B A

def incSet {n : Nat} (A B : Fin n → Bool) : Prop :=
  ¬ leSet A B ∧ ¬ leSet B A

inductive NPlusPt : Type where
  | a : NPlusPt
  | b : NPlusPt
  | c : NPlusPt
  | X : NPlusPt
  | Y : NPlusPt

def nplusLe : NPlusPt → NPlusPt → Prop
  | p, q =>
    p = q ∨
    (p = .a ∧ q = .X) ∨
    (p = .b ∧ q = .X) ∨
    (p = .c ∧ q = .X) ∨
    (p = .c ∧ q = .Y)

def isNPlus {n : Nat} (a b c X Y : Fin n → Bool) : Prop :=
  ltSet a X ∧ ltSet b X ∧ ltSet c X ∧ ltSet c Y ∧
  incSet a Y ∧ incSet b Y ∧ incSet X Y ∧
  incSet a b ∧ incSet a c ∧ incSet b c

theorem leSet_refl {n : Nat} (A : Fin n → Bool) : leSet A A :=
  fun _ h => h

theorem ltSet_of_le_witness {n : Nat} {A B : Fin n → Bool}
    (hle : leSet A B) (x : Fin n) (hxB : B x = true) (hxA : A x = false) :
    ltSet A B := by
  refine ⟨hle, fun hba => ?_⟩
  have h := hba x hxB
  rw [hxA] at h
  cases h

theorem incSet_of_witness {n : Nat} {A B : Fin n → Bool}
    (x : Fin n) (hxA : A x = true) (hxB : B x = false)
    (y : Fin n) (hyB : B y = true) (hyA : A y = false) :
    incSet A B := by
  constructor
  · intro hab; have h := hab x hxA; rw [hxB] at h; cases h
  · intro hba; have h := hba y hyB; rw [hyA] at h; cases h

theorem incSet_symm {n : Nat} {A B : Fin n → Bool} (h : incSet A B) : incSet B A :=
  ⟨h.2, h.1⟩

theorem isNPlus_ne_of_lt {n : Nat} {A B : Fin n → Bool} (h : ltSet A B) :
    ¬ SetEq A B := by
  intro heq
  apply h.2
  intro x hx
  rw [heq x]; exact hx

theorem isNPlus_ne_of_inc {n : Nat} {A B : Fin n → Bool} (h : incSet A B) :
    ¬ SetEq A B := by
  intro heq
  apply h.1
  intro x hx
  rw [← heq x]; exact hx

theorem isNPlus_gives_embedding {n : Nat} {a b c X Y : Fin n → Bool}
    (h : isNPlus a b c X Y) :
    ∃ f : NPlusPt → (Fin n → Bool),
      (∀ p q, SetEq (f p) (f q) → p = q) ∧
      (∀ p q, leSet (f p) (f q) ↔ nplusLe p q) := by
  let f : NPlusPt → (Fin n → Bool)
    | .a => a | .b => b | .c => c | .X => X | .Y => Y
  refine ⟨f, ?_, ?_⟩
  · intro p q hpq
    cases p <;> cases q <;> first
      | rfl
      | exact absurd hpq (isNPlus_ne_of_lt h.1)
      | exact absurd (fun x => (hpq x).symm) (isNPlus_ne_of_lt h.1)
      | exact absurd hpq (isNPlus_ne_of_lt h.2.1)
      | exact absurd (fun x => (hpq x).symm) (isNPlus_ne_of_lt h.2.1)
      | exact absurd hpq (isNPlus_ne_of_lt h.2.2.1)
      | exact absurd (fun x => (hpq x).symm) (isNPlus_ne_of_lt h.2.2.1)
      | exact absurd hpq (isNPlus_ne_of_lt h.2.2.2.1)
      | exact absurd (fun x => (hpq x).symm) (isNPlus_ne_of_lt h.2.2.2.1)
      | exact absurd hpq (isNPlus_ne_of_inc h.2.2.2.2.1)
      | exact absurd (fun x => (hpq x).symm) (isNPlus_ne_of_inc h.2.2.2.2.1)
      | exact absurd hpq (isNPlus_ne_of_inc h.2.2.2.2.2.1)
      | exact absurd (fun x => (hpq x).symm) (isNPlus_ne_of_inc h.2.2.2.2.2.1)
      | exact absurd hpq (isNPlus_ne_of_inc h.2.2.2.2.2.2.1)
      | exact absurd (fun x => (hpq x).symm) (isNPlus_ne_of_inc h.2.2.2.2.2.2.1)
      | exact absurd hpq (isNPlus_ne_of_inc h.2.2.2.2.2.2.2.1)
      | exact absurd (fun x => (hpq x).symm) (isNPlus_ne_of_inc h.2.2.2.2.2.2.2.1)
      | exact absurd hpq (isNPlus_ne_of_inc h.2.2.2.2.2.2.2.2.1)
      | exact absurd (fun x => (hpq x).symm) (isNPlus_ne_of_inc h.2.2.2.2.2.2.2.2.1)
      | exact absurd hpq (isNPlus_ne_of_inc h.2.2.2.2.2.2.2.2.2)
      | exact absurd (fun x => (hpq x).symm) (isNPlus_ne_of_inc h.2.2.2.2.2.2.2.2.2)
  · intro p q
    rcases h with ⟨haX, hbX, hcX, hcY, haY, hbY, hXY, hab, hac, hbc⟩
    cases p <;> cases q <;> constructor <;> intro hh
    all_goals first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      | exact leSet_refl _
      | exact haX.1 | exact hbX.1 | exact hcX.1 | exact hcY.1
      | exact absurd hh haX.2 | exact absurd hh hbX.2 | exact absurd hh hcX.2 | exact absurd hh hcY.2
      | exact absurd hh haY.1 | exact absurd hh haY.2
      | exact absurd hh hbY.1 | exact absurd hh hbY.2
      | exact absurd hh hXY.1 | exact absurd hh hXY.2
      | exact absurd hh hab.1 | exact absurd hh hab.2
      | exact absurd hh hac.1 | exact absurd hh hac.2
      | exact absurd hh hbc.1 | exact absurd hh hbc.2
      | (rcases hh with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
         · cases h0
         · cases h1 <;> cases h2
         · cases h1 <;> cases h2
         · cases h1 <;> cases h2
         · cases h1 <;> cases h2)

def isNPlusFree {n : Nat} (F : List (Fin n → Bool)) : Prop :=
  ∀ a b c X Y, a ∈ F → b ∈ F → c ∈ F → X ∈ F → Y ∈ F → ¬ isNPlus a b c X Y

def isNPlusSaturated {n : Nat} (F : List (Fin n → Bool)) : Prop :=
  isNPlusFree F ∧
  ∀ Z : Fin n → Bool, (¬ ∃ A ∈ F, SetEq Z A) →
    ∃ a b c X Y, a ∈ (Z :: F) ∧ b ∈ (Z :: F) ∧ c ∈ (Z :: F) ∧
      X ∈ (Z :: F) ∧ Y ∈ (Z :: F) ∧ isNPlus a b c X Y

def emptySet (n : Nat) : Fin n → Bool := fun _ => false
def fullSet (n : Nat) : Fin n → Bool := fun _ => true

/-! ## Section 2: Small list and finite-search helpers (zero Mathlib / zero Std) -/

def sublists {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs =>
    let rest := sublists xs
    rest ++ rest.map (x :: ·)

theorem length_sublists {α : Type} (xs : List α) :
    (sublists xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => simp [sublists]
  | cons _ rest ih =>
    simp [sublists, ih, Nat.pow_succ, Nat.mul_two]

theorem mem_sublists_sub {α : Type} {xs sub : List α} (h : sub ∈ sublists xs) :
    ∀ x, x ∈ sub → x ∈ xs := by
  induction xs generalizing sub with
  | nil =>
    simp [sublists] at h
    subst h
    intro x hx; cases hx
  | cons a rest ih =>
    simp [sublists] at h
    rcases h with h1 | ⟨t, ht, rfl⟩
    · intro x hx; exact List.mem_cons_of_mem a (ih h1 x hx)
    · intro x hx
      cases List.mem_cons.mp hx with
      | inl heq => subst heq; exact List.mem_cons_self ..
      | inr hxt => exact List.mem_cons_of_mem a (ih ht x hxt)

theorem mem_sublists_of_len_le2 {n : Nat}
    {xs : List (Fin n)} (hlen : xs.length ≤ 2) (P : Fin n → Bool) :
    ∃ sub ∈ sublists xs, ∀ x ∈ xs, (x ∈ sub ↔ P x = true) := by
  match xs with
  | [] =>
    exact ⟨[], by simp [sublists], fun _ h => by cases h⟩
  | [a] =>
    cases hPa : P a
    · exact ⟨[], by simp [sublists], fun x hx => by
        simp at hx; subst hx; simp [hPa]⟩
    · exact ⟨[a], by simp [sublists], fun x hx => by
        simp at hx; subst hx; simp [hPa]⟩
  | [a, b] =>
    cases hPa : P a <;> cases hPb : P b
    · exact ⟨[], by simp [sublists], fun x hx => by
        simp at hx; rcases hx with rfl | rfl <;> simp [hPa, hPb]⟩
    · refine ⟨[b], by simp [sublists], fun x hx => ?_⟩
      simp at hx; rcases hx with rfl | rfl <;> simp [hPa, hPb]
      intro hab; subst hab; rw [hPa] at hPb; cases hPb
    · refine ⟨[a], by simp [sublists], fun x hx => ?_⟩
      simp at hx; rcases hx with rfl | rfl <;> simp [hPa, hPb]
      intro hba; subst hba; rw [hPa] at hPb; cases hPb
    · exact ⟨[a, b], by simp [sublists], fun x hx => by
        simp at hx; rcases hx with rfl | rfl <;> simp [hPa, hPb]⟩
  | _ :: _ :: _ :: _ =>
    simp at hlen

def sub2 (m1 m2 : Bool × Bool) : Bool :=
  (!m1.1 || m2.1) && (!m1.2 || m2.2)

theorem no_nplus_bool2 :
    ∀ a1 a2 b1 b2 c1 c2 x1 x2 y1 y2 : Bool,
      sub2 (a1, a2) (x1, x2) = true → sub2 (b1, b2) (x1, x2) = true →
      sub2 (c1, c2) (x1, x2) = true → sub2 (c1, c2) (y1, y2) = true →
      sub2 (a1, a2) (b1, b2) = false → sub2 (b1, b2) (a1, a2) = false →
      sub2 (a1, a2) (c1, c2) = false → sub2 (c1, c2) (a1, a2) = false →
      sub2 (b1, b2) (c1, c2) = false → sub2 (c1, c2) (b1, b2) = false →
      sub2 (a1, a2) (y1, y2) = false → sub2 (b1, b2) (y1, y2) = false →
      sub2 (x1, x2) (y1, y2) = false → sub2 (y1, y2) (x1, x2) = false → False := by
  decide

theorem no_nplus_in_sublists_le2 {α : Type} {xs : List α} (hlen : xs.length ≤ 2)
    {s1 s2 s3 sX sY : List α}
    (h1 : s1 ∈ sublists xs) (h2 : s2 ∈ sublists xs) (h3 : s3 ∈ sublists xs)
    (hX : sX ∈ sublists xs) (hY : sY ∈ sublists xs)
    (h1X : ∀ z, z ∈ s1 → z ∈ sX) (h2X : ∀ z, z ∈ s2 → z ∈ sX)
    (h3X : ∀ z, z ∈ s3 → z ∈ sX) (h3Y : ∀ z, z ∈ s3 → z ∈ sY)
    (h12 : ¬ ∀ z, z ∈ s1 → z ∈ s2) (h21 : ¬ ∀ z, z ∈ s2 → z ∈ s1)
    (h13 : ¬ ∀ z, z ∈ s1 → z ∈ s3) (h31 : ¬ ∀ z, z ∈ s3 → z ∈ s1)
    (h23 : ¬ ∀ z, z ∈ s2 → z ∈ s3) (h32 : ¬ ∀ z, z ∈ s3 → z ∈ s2)
    (h1Y : ¬ ∀ z, z ∈ s1 → z ∈ sY) (h2Y : ¬ ∀ z, z ∈ s2 → z ∈ sY)
    (hXY : ¬ ∀ z, z ∈ sX → z ∈ sY) (hYX : ¬ ∀ z, z ∈ sY → z ∈ sX) : False := by
  match xs with
  | [] =>
    simp [sublists] at h1 h2; subst h1; subst h2
    exact h12 (fun _ hz => hz)
  | [a] =>
    simp [sublists] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact h12 (fun _ hz => hz)
    · exact h12 (fun _ hz => by cases hz)
    · exact h21 (fun _ hz => by cases hz)
    · exact h12 (fun _ hz => hz)
  | [a, b] =>
    letI := Classical.propDecidable
    let m (s : List α) : Bool × Bool := (decide (a ∈ s), decide (b ∈ s))
    have hsub_iff : ∀ {u v : List α}, u ∈ sublists [a, b] → v ∈ sublists [a, b] →
        (sub2 (m u) (m v) = true ↔ ∀ z, z ∈ u → z ∈ v) := by
      intro u v hu hv
      have hu_ab : ∀ z, z ∈ u → z = a ∨ z = b := fun z hz => by
        have := mem_sublists_sub hu z hz; simp at this; exact this
      constructor
      · intro hsb z hz
        simp only [sub2, m, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hsb
        rcases hu_ab z hz with rfl | rfl
        · exact hsb.1.resolve_left (fun h => h hz)
        · exact hsb.2.resolve_left (fun h => h hz)
      · intro hle
        simp only [sub2, m, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
        exact ⟨if h : a ∈ u then Or.inr (hle a h) else Or.inl h,
               if h : b ∈ u then Or.inr (hle b h) else Or.inl h⟩
    have to_f : ∀ {u v : List α}, u ∈ sublists [a, b] → v ∈ sublists [a, b] →
        (¬ ∀ z, z ∈ u → z ∈ v) → sub2 (m u) (m v) = false := fun {u v} hu hv hnl => by
      cases hh : sub2 (m u) (m v)
      · rfl
      · exact absurd ((hsub_iff hu hv).mp hh) hnl
    exact no_nplus_bool2 (m s1).1 (m s1).2 (m s2).1 (m s2).2 (m s3).1 (m s3).2
      (m sX).1 (m sX).2 (m sY).1 (m sY).2
      ((hsub_iff h1 hX).mpr h1X) ((hsub_iff h2 hX).mpr h2X)
      ((hsub_iff h3 hX).mpr h3X) ((hsub_iff h3 hY).mpr h3Y)
      (to_f h1 h2 h12) (to_f h2 h1 h21)
      (to_f h1 h3 h13) (to_f h3 h1 h31)
      (to_f h2 h3 h23) (to_f h3 h2 h32)
      (to_f h1 hY h1Y) (to_f h2 hY h2Y)
      (to_f hX hY hXY) (to_f hY hX hYX)
  | _ :: _ :: _ :: _ =>
    simp at hlen

theorem mem_take_subset {α : Type} {xs : List α} {t : Nat} {x : α}
    (h : x ∈ xs.take t) : x ∈ xs := by
  induction xs generalizing t with
  | nil => simp at h
  | cons a rest ih =>
    cases t with
    | zero => simp at h
    | succ t' =>
      simp [List.take] at h
      rcases h with rfl | h2
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem a (ih h2)

theorem take_mono_mem {α : Type} {xs : List α} {t1 t2 : Nat} {x : α}
    (hle : t1 ≤ t2) (h : x ∈ xs.take t1) : x ∈ xs.take t2 := by
  induction xs generalizing t1 t2 with
  | nil => simp at h
  | cons a rest ih =>
    cases t1 with
    | zero => simp at h
    | succ t1' =>
      cases t2 with
      | zero => omega
      | succ t2' =>
        simp [List.take] at h ⊢
        rcases h with rfl | h2
        · exact Or.inl rfl
        · exact Or.inr (ih (by omega) h2)

theorem take_succ_iff {α : Type} {xs : List α} {t : Nat} (ht : t < xs.length) :
    ∃ e, e ∈ xs ∧ ∀ x, x ∈ xs.take (t + 1) ↔ x ∈ xs.take t ∨ x = e := by
  induction xs generalizing t with
  | nil => simp at ht
  | cons a rest ih =>
    cases t with
    | zero =>
      exact ⟨a, List.mem_cons_self .., fun x => by simp⟩
    | succ t' =>
      have ht' : t' < rest.length := by simp at ht; omega
      rcases ih ht' with ⟨e, he, hiff⟩
      exact ⟨e, List.mem_cons_of_mem a he, fun x => by simp [List.take, hiff x, or_assoc]⟩

theorem take_len_eq {α : Type} (xs : List α) : xs.take xs.length = xs :=
  List.take_length

/-- Find the largest `t <= xs.length` such that `∀ x ∈ xs.take t, bad x = true`. -/
theorem find_first_good {α : Type} (xs : List α) (bad : α → Bool)
    (hnotall : ∃ x ∈ xs, bad x = false) :
    ∃ t e, t < xs.length ∧ e ∈ xs ∧ bad e = false ∧
      (∀ x, x ∈ xs.take t → bad x = true) ∧
      (∀ x, x ∈ xs.take (t + 1) ↔ x ∈ xs.take t ∨ x = e) := by
  induction xs with
  | nil =>
    rcases hnotall with ⟨_, hx, _⟩; cases hx
  | cons a rest ih =>
    cases ha : bad a
    · exact ⟨0, a, by simp, List.mem_cons_self .., ha, fun _ h => by simp at h, fun _ => by simp⟩
    · have hrest : ∃ x ∈ rest, bad x = false := by
        rcases hnotall with ⟨x, hx, hbx⟩
        cases List.mem_cons.mp hx with
        | inl heq => subst heq; rw [ha] at hbx; cases hbx
        | inr hr => exact ⟨x, hr, hbx⟩
      rcases ih hrest with ⟨t, e, ht, he, hbe, hall, hstep⟩
      refine ⟨t + 1, e, by simp; omega, List.mem_cons_of_mem a he, hbe, ?_, ?_⟩
      · intro x hx
        simp [List.take] at hx
        rcases hx with rfl | hx'
        · exact ha
        · exact hall x hx'
      · intro x
        simp [List.take, hstep x, or_assoc]

theorem elem_fin_iff {n : Nat} {x : Fin n} {xs : List (Fin n)} :
    xs.elem x = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [List.elem]
  | cons a rest ih =>
    simp [List.elem]
    cases h : (x == a)
    · have hne : x ≠ a := fun heq => by subst heq; simp at h
      simp [hne]
    · have heq : x = a := eq_of_beq h
      simp [heq]

theorem elem_fin_false_iff {n : Nat} {x : Fin n} {xs : List (Fin n)} :
    xs.elem x = false ↔ x ∉ xs := by
  constructor
  · intro h hm
    have := (elem_fin_iff (x := x) (xs := xs)).mpr hm
    rw [h] at this; cases this
  · intro hnm
    cases h : xs.elem x
    · rfl
    · exact absurd ((elem_fin_iff (x := x) (xs := xs)).mp h) hnm

theorem exists_fin_of_not_forall {n : Nat} {P : Fin n → Bool}
    (h : ¬ ∀ x : Fin n, P x = true) : ∃ x : Fin n, P x = false := by
  apply Classical.byContradiction
  intro hne
  apply h
  intro x
  cases hx : P x
  · exact absurd ⟨x, hx⟩ hne
  · rfl

theorem exists_nat_lt_of_not_forall (m : Nat) (P : Nat → Bool)
    (h : ¬ ∀ c, c < m → P c = true) : ∃ c, c < m ∧ P c = false := by
  apply Classical.byContradiction
  intro hne
  apply h
  intro c hc
  cases hx : P c
  · exact absurd ⟨c, hc, hx⟩ hne
  · rfl

theorem sum_range_le_mul (m B : Nat) (f : Nat → Nat)
    (hf : ∀ c, c < m → f c ≤ B) :
    ((List.range m).map f).sum ≤ m * B := by
  induction m with
  | zero => simp
  | succ m' ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have h1 := ih (fun c hc => hf c (by omega))
    have h2 := hf m' (by omega)
    rw [Nat.succ_mul]
    omega

theorem sum_range_add (m : Nat) (f g : Nat → Nat) :
    ((List.range m).map (fun c => f c + g c)).sum =
    ((List.range m).map f).sum + ((List.range m).map g).sum := by
  induction m with
  | zero => simp
  | succ m' ih =>
    rw [List.range_succ, List.map_append, List.sum_append,
        List.map_append, List.sum_append, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, ih]
    omega

theorem sum_range_eq_const (m C : Nat) (f : Nat → Nat)
    (hf : ∀ c, c < m → f c = C) :
    ((List.range m).map f).sum = m * C := by
  induction m with
  | zero => simp
  | succ m' ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have h1 := ih (fun c hc => hf c (by omega))
    have h2 := hf m' (by omega)
    rw [Nat.succ_mul, h1, h2]

theorem sum_range_le_sum (m : Nat) (f g : Nat → Nat)
    (h : ∀ c, c < m → f c ≤ g c) :
    ((List.range m).map f).sum ≤ ((List.range m).map g).sum := by
  induction m with
  | zero => simp
  | succ m' ih =>
    rw [List.range_succ, List.map_append, List.sum_append,
        List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have h1 := ih (fun c hc => h c (by omega))
    have h2 := h m' (by omega)
    omega

theorem sum_range_indicator_le (m : Nat) (p : Nat → Bool) :
    ((List.range m).map (fun c => if p c then 1 else 0)).sum ≤ m := by
  calc ((List.range m).map (fun c => if p c then 1 else 0)).sum
      ≤ m * 1 := sum_range_le_mul m 1 _ (fun c _ => by split <;> omega)
    _ = m := Nat.mul_one m

theorem length_flatten_map {α β : Type} (xs : List α) (f : α → List β) :
    (xs.map f).flatten.length = (xs.map (fun x => (f x).length)).sum := by
  induction xs with
  | nil => simp
  | cons _ rest ih => simp [ih]

theorem pick_two_other (m c : Nat) (hm : 3 ≤ m) (hc : c < m) :
    ∃ c1 c2, c1 < m ∧ c2 < m ∧ c1 ≠ c ∧ c2 ≠ c ∧ c1 ≠ c2 := by
  match c with
  | 0 => exact ⟨1, 2, by omega, by omega, by omega, by omega, by omega⟩
  | 1 => exact ⟨0, 2, by omega, by omega, by omega, by omega, by omega⟩
  | _ + 2 => exact ⟨0, 1, by omega, by omega, by omega, by omega, by omega⟩

theorem pick_one_other (m c1 c2 : Nat) (hm : 3 ≤ m) :
    ∃ c3, c3 < m ∧ c3 ≠ c1 ∧ c3 ≠ c2 := by
  by_cases h0 : 0 ≠ c1 ∧ 0 ≠ c2
  · exact ⟨0, by omega, h0.1, h0.2⟩
  · by_cases h1 : 1 ≠ c1 ∧ 1 ≠ c2
    · exact ⟨1, by omega, h1.1, h1.2⟩
    · exact ⟨2, by omega, by omega, by omega⟩

theorem sum_filter_range_le (m : Nat) (q : Nat → Nat)
    (_hq : ∀ c, c < m → q c ≤ m) :
    ((List.range m).filter (fun c => decide (q c < m))).length ≤ m := by
  have h := List.length_filter_le (fun c => decide (q c < m)) (List.range m)
  rw [List.length_range] at h
  exact h

/-! ## Section 3: Abstract 3-partition framework (`ThreePart`) -/

def cycNext (i : Fin 3) : Fin 3 :=
  match i with
  | ⟨0, _⟩ => ⟨1, by omega⟩
  | ⟨1, _⟩ => ⟨2, by omega⟩
  | ⟨2, _⟩ => ⟨0, by omega⟩

def cycPrev (i : Fin 3) : Fin 3 :=
  match i with
  | ⟨0, _⟩ => ⟨2, by omega⟩
  | ⟨1, _⟩ => ⟨0, by omega⟩
  | ⟨2, _⟩ => ⟨1, by omega⟩

theorem cycNext_ne (i : Fin 3) : cycNext i ≠ i := by
  cases i with | mk v hv => match v with | 0 | 1 | 2 => intro h; have := congrArg Fin.val h; simp [cycNext] at this

theorem cycPrev_ne (i : Fin 3) : cycPrev i ≠ i := by
  cases i with | mk v hv => match v with | 0 | 1 | 2 => intro h; have := congrArg Fin.val h; simp [cycPrev] at this

theorem cycPrev_ne_next (i : Fin 3) : cycPrev i ≠ cycNext i := by
  cases i with | mk v hv => match v with | 0 | 1 | 2 => intro h; have := congrArg Fin.val h; simp [cycPrev, cycNext] at this

theorem cycPrev_next (i : Fin 3) : cycPrev (cycNext i) = i := by
  cases i with | mk v hv => match v with | 0 | 1 | 2 => rfl

theorem cycNext_prev (i : Fin 3) : cycNext (cycPrev i) = i := by
  cases i with | mk v hv => match v with | 0 | 1 | 2 => rfl

theorem cycNext_next (i : Fin 3) : cycNext (cycNext i) = cycPrev i := by
  cases i with | mk v hv => match v with | 0 | 1 | 2 => rfl

theorem fin3_cases (i j : Fin 3) :
    j = i ∨ j = cycNext i ∨ j = cycPrev i := by
  cases i with | mk iv ih =>
  cases j with | mk jv jh =>
  match iv, jv with
  | 0, 0 | 1, 1 | 2, 2 => exact Or.inl rfl
  | 0, 1 | 1, 2 | 2, 0 => exact Or.inr (Or.inl rfl)
  | 0, 2 | 1, 0 | 2, 1 => exact Or.inr (Or.inr rfl)

structure ThreePart (n : Nat) where
  w : Fin 3 → Fin n
  w_inj : ∀ i j, w i = w j → i = j
  g : Fin n → Bool
  g_cover : ∀ x : Fin n, g x = true ∨ x = w 0 ∨ x = w 1 ∨ x = w 2
  g_disj_w : ∀ i, g (w i) = false
  numParts : Fin 3 → Nat
  numParts_ge3 : ∀ i, 3 ≤ numParts i
  part : Fin 3 → Nat → Fin n → Bool
  part_sub_g : ∀ i c x, c < numParts i → part i c x = true → g x = true
  part_cover : ∀ i x, g x = true → ∃ c, c < numParts i ∧ part i c x = true
  part_disj : ∀ i c1 c2 x, c1 < numParts i → c2 < numParts i →
    part i c1 x = true → part i c2 x = true → c1 = c2
  lowEx : Fin 3 → Nat → List (Fin n)
  hiEx : Fin 3 → Nat → List (Fin n)
  lowEx_in_part : ∀ i c x, c < numParts i → x ∈ lowEx i c → part i c x = true
  hiEx_in_part : ∀ i c x, c < numParts i → x ∈ hiEx i c → part i c x = true
  hiEx_len_le2 : ∀ i c, c < numParts i → (hiEx i c).length ≤ 2
  core_clean : ∀ i c, c < numParts i →
    ∃ x, part i c x = true ∧ x ∉ lowEx i c ∧ x ∉ hiEx i c
  core_hit : ∀ i c d, c < numParts i → d < numParts (cycPrev i) →
    ∃ x, part i c x = true ∧ x ∉ lowEx i c ∧
         part (cycPrev i) d x = true ∧ x ∉ hiEx (cycPrev i) d
  low_cover : ∀ i c d x y, c < numParts i → d < numParts (cycPrev i) →
    part i c x = true → part i c y = true →
    part (cycPrev i) d x = true → part (cycPrev i) d y = true →
    x ≠ y → x ∈ lowEx i c ∨ y ∈ lowEx i c
  hi_sat : ∀ i c (B : Fin n → Bool), c < numParts i →
    (∃ x, B x = true) →
    (∀ x, B x = true → part i c x = true) →
    (∀ d, d < numParts (cycNext i) →
      ∃ x, part i c x = true ∧ part (cycNext i) d x = true ∧ B x = false) →
    (∀ x, B x = true → x ∈ hiEx i c) ∨
    (∃ d, d < numParts (cycNext i) ∧
     ∃ t, t ≤ (lowEx (cycNext i) d).length ∧
       ∀ x, part (cycNext i) d x = true → x ∉ (lowEx (cycNext i) d).take t →
            part i c x = true → B x = true)

namespace ThreePart

variable {n : Nat} (T : ThreePart n)

def lowSet (i : Fin 3) (c t : Nat) : Fin n → Bool :=
  fun x => (T.part i c x && !((T.lowEx i c).take t).elem x) || decide (x = T.w i)

def hiSet (i : Fin 3) (c : Nat) (sub : List (Fin n)) : Fin n → Bool :=
  fun x => (T.g x && !T.part i c x) || sub.elem x || decide (x = T.w i) || decide (x = T.w (cycNext i))

def pairSet (i : Fin 3) : Fin n → Bool :=
  fun x => decide (x = T.w i) || decide (x = T.w (cycNext i))

def topGSet (i : Fin 3) : Fin n → Bool :=
  fun x => T.g x || decide (x = T.w i)

inductive MemFi (i : Fin 3) : (Fin n → Bool) → Prop where
  | low (c t : Nat) (hc : c < T.numParts i) (ht : t ≤ (T.lowEx i c).length) :
      MemFi i (T.lowSet i c t)
  | hi (c : Nat) (sub : List (Fin n)) (hc : c < T.numParts i) (hs : sub ∈ sublists (T.hiEx i c)) :
      MemFi i (T.hiSet i c sub)
  | pair : MemFi i (T.pairSet i)
  | topG : MemFi i (T.topGSet i)

def lineList (i : Fin 3) (c : Nat) : List (Fin n → Bool) :=
  (List.range ((T.lowEx i c).length + 1)).map (fun t => T.lowSet i c t) ++
  (sublists (T.hiEx i c)).map (fun sub => T.hiSet i c sub)

def FiList (i : Fin 3) : List (Fin n → Bool) :=
  [T.pairSet i, T.topGSet i] ++
  ((List.range (T.numParts i)).map (T.lineList i)).flatten

def family : List (Fin n → Bool) :=
  [emptySet n, fullSet n] ++ T.FiList 0 ++ T.FiList 1 ++ T.FiList 2

theorem length_lineList (i : Fin 3) (c : Nat) :
    (T.lineList i c).length = ((T.lowEx i c).length + 1) + 2 ^ (T.hiEx i c).length := by
  simp [lineList, length_sublists]

theorem length_FiList (i : Fin 3) :
    (T.FiList i).length =
      2 + ((List.range (T.numParts i)).map
            (fun c => (T.lowEx i c).length + 1 + 2 ^ (T.hiEx i c).length)).sum := by
  unfold FiList
  rw [List.length_append, length_flatten_map]
  simp only [List.length_cons, List.length_nil]
  have : ((List.range (T.numParts i)).map (fun c => (T.lineList i c).length)).sum =
      ((List.range (T.numParts i)).map (fun c => (T.lowEx i c).length + 1 + 2 ^ (T.hiEx i c).length)).sum :=
    Nat.le_antisymm
      (sum_range_le_sum _ _ _ (fun c _ => by rw [T.length_lineList]; exact Nat.le_refl _))
      (sum_range_le_sum _ _ _ (fun c _ => by rw [T.length_lineList]; exact Nat.le_refl _))
  rw [this]

theorem length_family :
    T.family.length = 2 + (T.FiList 0).length + (T.FiList 1).length + (T.FiList 2).length := by
  unfold family
  simp only [List.length_append, List.length_cons, List.length_nil]

theorem mem_FiList_iff {i : Fin 3} {A : Fin n → Bool} :
    A ∈ T.FiList i ↔ T.MemFi i A := by
  constructor
  · intro h
    unfold FiList at h
    rw [List.mem_append] at h
    rcases h with hp | hf
    · simp at hp
      rcases hp with rfl | rfl
      · exact MemFi.pair
      · exact MemFi.topG
    · rw [List.mem_flatten] at hf
      rcases hf with ⟨l, hl, hAl⟩
      rw [List.mem_map] at hl
      rcases hl with ⟨c, hc, rfl⟩
      rw [List.mem_range] at hc
      unfold lineList at hAl
      rw [List.mem_append] at hAl
      rcases hAl with hlow | hhi
      · rw [List.mem_map] at hlow
        rcases hlow with ⟨t, ht, rfl⟩
        rw [List.mem_range] at ht
        exact MemFi.low c t hc (by omega)
      · rw [List.mem_map] at hhi
        rcases hhi with ⟨sub, hs, rfl⟩
        exact MemFi.hi c sub hc hs
  · intro h
    unfold FiList
    cases h with
    | low c t hc ht =>
      apply List.mem_append_right
      rw [List.mem_flatten]
      refine ⟨T.lineList i c, List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩, ?_⟩
      unfold lineList
      exact List.mem_append_left _ (List.mem_map.mpr ⟨t, List.mem_range.mpr (by omega), rfl⟩)
    | hi c sub hc hs =>
      apply List.mem_append_right
      rw [List.mem_flatten]
      refine ⟨T.lineList i c, List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩, ?_⟩
      unfold lineList
      exact List.mem_append_right _ (List.mem_map.mpr ⟨sub, hs, rfl⟩)
    | pair => exact List.mem_append_left _ (by simp)
    | topG => exact List.mem_append_left _ (by simp)

theorem mem_family_iff {A : Fin n → Bool} :
    A ∈ T.family ↔ A = emptySet n ∨ A = fullSet n ∨ T.MemFi 0 A ∨ T.MemFi 1 A ∨ T.MemFi 2 A := by
  unfold family
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, T.mem_FiList_iff]
  constructor
  · intro h
    rcases h with (((h0 | h1) | h2) | h3)
    · rcases h0 with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h3)))
  · intro h
    rcases h with rfl | rfl | h0 | h1 | h2
    · exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr rfl)))
    · exact Or.inl (Or.inl (Or.inr h0))
    · exact Or.inl (Or.inr h1)
    · exact Or.inr h2

theorem w_ne {i j : Fin 3} (h : i ≠ j) : T.w i ≠ T.w j :=
  fun heq => h (T.w_inj i j heq)

theorem g_elem_ne_w {i : Fin 3} {x : Fin n} (hg : T.g x = true) : x ≠ T.w i :=
  fun heq => by subst heq; rw [T.g_disj_w i] at hg; cases hg

theorem part_false_of_w {i j : Fin 3} {c : Nat} (hc : c < T.numParts i) :
    T.part i c (T.w j) = false := by
  cases h : T.part i c (T.w j)
  · rfl
  · have hg := T.part_sub_g i c (T.w j) hc h
    rw [T.g_disj_w j] at hg; cases hg

theorem part_false_of_ne {i : Fin 3} {c1 c2 : Nat} {x : Fin n}
    (hc1 : c1 < T.numParts i) (hc2 : c2 < T.numParts i) (hne : c1 ≠ c2)
    (hx : T.part i c1 x = true) : T.part i c2 x = false := by
  cases h : T.part i c2 x
  · rfl
  · exact absurd (T.part_disj i c1 c2 x hc1 hc2 hx h) hne

theorem elem_sub_false_of_w {i j : Fin 3} {c : Nat} {sub : List (Fin n)}
    (hc : c < T.numParts i) (hs : sub ∈ sublists (T.hiEx i c)) :
    sub.elem (T.w j) = false := by
  rw [elem_fin_false_iff]
  intro hm
  have h1 := T.hiEx_in_part i c (T.w j) hc (mem_sublists_sub hs _ hm)
  rw [T.part_false_of_w hc] at h1; cases h1

theorem elem_sub_false_of_not_part {i : Fin 3} {c : Nat} {sub : List (Fin n)} {x : Fin n}
    (hc : c < T.numParts i) (hs : sub ∈ sublists (T.hiEx i c))
    (hnp : T.part i c x = false) : sub.elem x = false := by
  rw [elem_fin_false_iff]
  intro hm
  have h1 := T.hiEx_in_part i c x hc (mem_sublists_sub hs _ hm)
  rw [hnp] at h1; cases h1

theorem low_mem_true {i : Fin 3} {c t : Nat} {x : Fin n}
    (hpx : T.part i c x = true) (hnl : x ∉ T.lowEx i c) :
    T.lowSet i c t x = true := by
  have hnt : x ∉ (T.lowEx i c).take t := fun hm => hnl (mem_take_subset hm)
  simp [lowSet, hpx, hnt]

theorem low_mem_wi (i : Fin 3) (c t : Nat) : T.lowSet i c t (T.w i) = true := by
  simp [lowSet]

theorem low_not_w_ne {i j : Fin 3} {c t : Nat} (hc : c < T.numParts i) (hij : j ≠ i) :
    T.lowSet i c t (T.w j) = false := by
  simp [lowSet, T.part_false_of_w hc, T.w_ne hij]

theorem hi_not_clean {i : Fin 3} {c : Nat} {sub : List (Fin n)} {x : Fin n}
    (hc : c < T.numParts i) (hs : sub ∈ sublists (T.hiEx i c))
    (hpx : T.part i c x = true) (hnh : x ∉ T.hiEx i c) :
    T.hiSet i c sub x = false := by
  have hns : x ∉ sub := fun hm => hnh (mem_sublists_sub hs _ hm)
  have hgx := T.part_sub_g i c x hc hpx
  simp [hiSet, hpx, hns, T.g_elem_ne_w hgx]

theorem hi_mem_other_part {i : Fin 3} {c1 c2 : Nat} {sub : List (Fin n)} {x : Fin n}
    (hc1 : c1 < T.numParts i) (hc2 : c2 < T.numParts i) (hne : c1 ≠ c2)
    (hx : T.part i c1 x = true) :
    T.hiSet i c2 sub x = true := by
  simp [hiSet, T.part_sub_g i c1 x hc1 hx, T.part_false_of_ne hc1 hc2 hne hx]

theorem hi_not_w_prev {i : Fin 3} {c : Nat} {sub : List (Fin n)}
    (hc : c < T.numParts i) (hs : sub ∈ sublists (T.hiEx i c)) :
    T.hiSet i c sub (T.w (cycPrev i)) = false := by
  have hns : T.w (cycPrev i) ∉ sub := (elem_fin_false_iff.mp (T.elem_sub_false_of_w hc hs))
  simp [hiSet, T.g_disj_w, hns, T.w_ne (cycPrev_ne i), T.w_ne (cycPrev_ne_next i)]

theorem memFi_has_wi {i : Fin 3} {A : Fin n → Bool} (hA : T.MemFi i A) :
    A (T.w i) = true := by
  cases hA with
  | low => simp [lowSet]
  | hi => simp [hiSet]
  | pair => simp [pairSet]
  | topG => simp [topGSet]

theorem memFi_has_g {i : Fin 3} {A : Fin n → Bool} (hA : T.MemFi i A) :
    A = T.pairSet i ∨ ∃ x, T.g x = true ∧ A x = true := by
  cases hA with
  | low c t hc _ =>
    right
    rcases T.core_clean i c hc with ⟨x, hx, hnl, _⟩
    exact ⟨x, T.part_sub_g i c x hc hx, T.low_mem_true hx hnl⟩
  | hi c sub hc _ =>
    right
    rcases pick_two_other (T.numParts i) c (T.numParts_ge3 i) hc with ⟨c1, _, hc1, _, hne, _, _⟩
    rcases T.core_clean i c1 hc1 with ⟨x, hx, _, _⟩
    exact ⟨x, T.part_sub_g i c1 x hc1 hx, T.hi_mem_other_part hc1 hc hne hx⟩
  | pair => left; rfl
  | topG =>
    right
    rcases T.core_clean i 0 (by have := T.numParts_ge3 i; omega) with ⟨x, hx, _, _⟩
    have hgx := T.part_sub_g i 0 x (by have := T.numParts_ge3 i; omega) hx
    exact ⟨x, hgx, by simp [topGSet, hgx]⟩

theorem memFi_w_only {i j : Fin 3} {A : Fin n → Bool} (hA : T.MemFi i A)
    (hj : j ≠ i) (hAj : A (T.w j) = true) :
    j = cycNext i ∧ (A = T.pairSet i ∨ ∃ c sub, c < T.numParts i ∧ sub ∈ sublists (T.hiEx i c) ∧ A = T.hiSet i c sub) := by
  cases hA with
  | low c t hc _ =>
    have h := T.low_not_w_ne (t := t) hc hj
    rw [h] at hAj; cases hAj
  | hi c sub hc hs =>
    have hns : T.w j ∉ sub := elem_fin_false_iff.mp (T.elem_sub_false_of_w hc hs)
    simp [hiSet, T.g_disj_w j, hns, T.w_ne hj] at hAj
    exact ⟨T.w_inj j (cycNext i) hAj, Or.inr ⟨c, sub, hc, hs, rfl⟩⟩
  | pair =>
    simp [pairSet, T.w_ne hj] at hAj
    exact ⟨T.w_inj j (cycNext i) hAj, Or.inl rfl⟩
  | topG =>
    simp [topGSet, T.g_disj_w j, T.w_ne hj] at hAj

theorem memFi_not_w_prev {i : Fin 3} {A : Fin n → Bool} (hA : T.MemFi i A) :
    A (T.w (cycPrev i)) = false := by
  cases h : A (T.w (cycPrev i))
  · rfl
  · exact absurd (T.memFi_w_only hA (cycPrev_ne i) h).1 (cycPrev_ne_next i)

theorem cross_not_le {i j : Fin 3} {A B : Fin n → Bool}
    (hij : i ≠ j) (hA : T.MemFi i A) (hB : T.MemFi j B) :
    ¬ leSet A B := by
  intro hle
  have hwi : B (T.w i) = true := hle (T.w i) (T.memFi_has_wi hA)
  have ⟨hi_eq, hBform⟩ := T.memFi_w_only hB hij hwi
  have hj_eq : j = cycPrev i := by rw [hi_eq, cycPrev_next]
  rcases hBform with rfl | ⟨d, subB, hd, hsB, rfl⟩
  · rcases T.memFi_has_g hA with rfl | ⟨x, hgx, hAx⟩
    · have hwn : (T.pairSet j) (T.w (cycNext i)) = true := hle (T.w (cycNext i)) (by simp [pairSet])
      have h1 : cycNext i ≠ j := by rw [hj_eq]; exact (cycPrev_ne_next i).symm
      have h2 : cycNext i ≠ cycNext j := by rw [hj_eq, cycNext_prev]; exact cycNext_ne i
      simp [pairSet, T.w_ne h1, T.w_ne h2] at hwn
    · have hBx : (T.pairSet j) x = true := hle x hAx
      simp [pairSet, T.g_elem_ne_w hgx] at hBx
  · cases hA with
    | low c t hc _ =>
      have hd' : d < T.numParts (cycPrev i) := by rw [← hj_eq]; exact hd
      rcases T.core_hit i c d hc hd' with ⟨x, hxc, hxnlow, hxd, hxnhi⟩
      have hxd' : T.part j d x = true := by rw [hj_eq]; exact hxd
      have hxnhi' : x ∉ T.hiEx j d := by rw [hj_eq]; exact hxnhi
      have hBx := hle x (T.low_mem_true hxc hxnlow)
      rw [T.hi_not_clean hd hsB hxd' hxnhi'] at hBx; cases hBx
    | hi c subA hc hsA =>
      have hwn := hle (T.w (cycNext i)) (by simp [hiSet])
      have hcp : cycNext i = cycPrev j := by
        rw [hj_eq]; cases i with | mk v hv => match v with | 0 | 1 | 2 => rfl
      rw [hcp, T.hi_not_w_prev hd hsB] at hwn; cases hwn
    | pair =>
      have hwn := hle (T.w (cycNext i)) (by simp [pairSet])
      have hcp : cycNext i = cycPrev j := by
        rw [hj_eq]; cases i with | mk v hv => match v with | 0 | 1 | 2 => rfl
      rw [hcp, T.hi_not_w_prev hd hsB] at hwn; cases hwn
    | topG =>
      rcases T.core_clean j d hd with ⟨x, hxd, _, hxnhi⟩
      have hgx := T.part_sub_g j d x hd hxd
      have hBx := hle x (by simp [topGSet, hgx])
      rw [T.hi_not_clean hd hsB hxd hxnhi] at hBx; cases hBx

theorem cross_inc {i j : Fin 3} {A B : Fin n → Bool}
    (hij : i ≠ j) (hA : T.MemFi i A) (hB : T.MemFi j B) : incSet A B :=
  ⟨T.cross_not_le hij hA hB, T.cross_not_le hij.symm hB hA⟩

-- Within-F_i structural lemmas
theorem low_le_low_eq_c {i : Fin 3} {c1 c2 t1 t2 : Nat}
    (hc1 : c1 < T.numParts i) (hc2 : c2 < T.numParts i)
    (hle : leSet (T.lowSet i c1 t1) (T.lowSet i c2 t2)) : c1 = c2 := by
  rcases T.core_clean i c1 hc1 with ⟨x, hx1, hnl1, _⟩
  have h2 := hle x (T.low_mem_true hx1 hnl1)
  have hgx := T.part_sub_g i c1 x hc1 hx1
  simp [lowSet, T.g_elem_ne_w hgx] at h2
  exact T.part_disj i c1 c2 x hc1 hc2 hx1 h2.1

theorem low_le_low_of_le {i : Fin 3} {c t1 t2 : Nat} (ht : t2 ≤ t1) :
    leSet (T.lowSet i c t1) (T.lowSet i c t2) := by
  intro x hx
  simp only [lowSet, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hx ⊢
  rcases hx with ⟨hpx, hne⟩ | hwi
  · left
    refine ⟨hpx, ?_⟩
    rw [elem_fin_false_iff] at hne ⊢
    exact fun hm => hne (take_mono_mem ht hm)
  · exact Or.inr hwi

theorem low_chain_comp {i : Fin 3} {c t1 t2 : Nat} :
    leSet (T.lowSet i c t1) (T.lowSet i c t2) ∨ leSet (T.lowSet i c t2) (T.lowSet i c t1) := by
  by_cases h : t2 ≤ t1
  · exact Or.inl (T.low_le_low_of_le h)
  · exact Or.inr (T.low_le_low_of_le (by omega))

theorem low_le_hi_of_ne {i : Fin 3} {c1 c2 t : Nat} {sub : List (Fin n)}
    (hc1 : c1 < T.numParts i) (hc2 : c2 < T.numParts i) (hne : c1 ≠ c2) :
    leSet (T.lowSet i c1 t) (T.hiSet i c2 sub) := by
  intro x hx
  simp only [lowSet, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hx
  rcases hx with ⟨hpx, _⟩ | rfl
  · exact T.hi_mem_other_part hc1 hc2 hne hpx
  · simp [hiSet]

theorem low_not_le_hi_same {i : Fin 3} {c t : Nat} {sub : List (Fin n)}
    (hc : c < T.numParts i) (hs : sub ∈ sublists (T.hiEx i c)) :
    ¬ leSet (T.lowSet i c t) (T.hiSet i c sub) := by
  intro hle
  rcases T.core_clean i c hc with ⟨x, hpx, hnl, hnh⟩
  have h := hle x (T.low_mem_true hpx hnl)
  rw [T.hi_not_clean hc hs hpx hnh] at h; cases h

theorem hi_not_le_low {i : Fin 3} {c1 c2 t : Nat} {sub : List (Fin n)}
    (hc2 : c2 < T.numParts i) :
    ¬ leSet (T.hiSet i c1 sub) (T.lowSet i c2 t) := by
  intro hle
  have h := hle (T.w (cycNext i)) (by simp [hiSet])
  rw [T.low_not_w_ne hc2 (cycNext_ne i)] at h; cases h

theorem hi_not_le_hi_of_ne {i : Fin 3} {c1 c2 : Nat} {sub1 sub2 : List (Fin n)}
    (hc1 : c1 < T.numParts i) (hc2 : c2 < T.numParts i) (hne : c1 ≠ c2)
    (hs2 : sub2 ∈ sublists (T.hiEx i c2)) :
    ¬ leSet (T.hiSet i c1 sub1) (T.hiSet i c2 sub2) := by
  intro hle
  rcases T.core_clean i c2 hc2 with ⟨x, hpx, _, hnh⟩
  have h1 := T.hi_mem_other_part (sub := sub1) hc2 hc1 hne.symm hpx
  have h2 := hle x h1
  rw [T.hi_not_clean hc2 hs2 hpx hnh] at h2; cases h2

theorem hi_le_hi_same_iff {i : Fin 3} {c : Nat} {sub1 sub2 : List (Fin n)}
    (hc : c < T.numParts i) (hs1 : sub1 ∈ sublists (T.hiEx i c))
    (_hs2 : sub2 ∈ sublists (T.hiEx i c)) :
    leSet (T.hiSet i c sub1) (T.hiSet i c sub2) ↔ ∀ z, z ∈ sub1 → z ∈ sub2 := by
  constructor
  · intro hle z hz
    have h1 : T.hiSet i c sub1 z = true := by simp [hiSet, hz]
    have h2 := hle z h1
    have hpz := T.hiEx_in_part i c z hc (mem_sublists_sub hs1 z hz)
    have hgz := T.part_sub_g i c z hc hpz
    simp [hiSet, hpz, T.g_elem_ne_w hgz] at h2
    exact h2
  · intro hsub x hx
    simp only [hiSet, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hx ⊢
    rcases hx with ((h1 | h2) | h3) | h4
    · exact Or.inl (Or.inl (Or.inl h1))
    · exact Or.inl (Or.inl (Or.inr (elem_fin_iff.mpr (hsub x (elem_fin_iff.mp h2)))))
    · exact Or.inl (Or.inr h3)
    · exact Or.inr h4

theorem hi_not_le_topG {i : Fin 3} {c : Nat} {sub : List (Fin n)} :
    ¬ leSet (T.hiSet i c sub) (T.topGSet i) := by
  intro hle
  have h := hle (T.w (cycNext i)) (by simp [hiSet])
  simp [topGSet, T.g_disj_w, T.w_ne (cycNext_ne i)] at h

theorem topG_not_le_hi {i : Fin 3} {c : Nat} {sub : List (Fin n)}
    (hc : c < T.numParts i) (hs : sub ∈ sublists (T.hiEx i c)) :
    ¬ leSet (T.topGSet i) (T.hiSet i c sub) := by
  intro hle
  rcases T.core_clean i c hc with ⟨x, hpx, _, hnh⟩
  have h := hle x (by simp [topGSet, T.part_sub_g i c x hc hpx])
  rw [T.hi_not_clean hc hs hpx hnh] at h; cases h

theorem low_le_topG {i : Fin 3} {c t : Nat} (hc : c < T.numParts i) :
    leSet (T.lowSet i c t) (T.topGSet i) := by
  intro x hx
  simp only [lowSet, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hx
  simp only [topGSet, Bool.or_eq_true, decide_eq_true_eq]
  rcases hx with ⟨hpx, _⟩ | rfl
  · exact Or.inl (T.part_sub_g i c x hc hpx)
  · exact Or.inr rfl

theorem pair_le_hi {i : Fin 3} {c : Nat} {sub : List (Fin n)} :
    leSet (T.pairSet i) (T.hiSet i c sub) := by
  intro x hx
  simp only [pairSet, Bool.or_eq_true, decide_eq_true_eq] at hx
  simp only [hiSet, Bool.or_eq_true, decide_eq_true_eq]
  rcases hx with rfl | rfl
  · exact Or.inl (Or.inr rfl)
  · exact Or.inr rfl

theorem pair_not_le_low {i : Fin 3} {c t : Nat} (hc : c < T.numParts i) :
    ¬ leSet (T.pairSet i) (T.lowSet i c t) := by
  intro hle
  have h := hle (T.w (cycNext i)) (by simp [pairSet])
  rw [T.low_not_w_ne hc (cycNext_ne i)] at h; cases h

theorem pair_not_le_topG {i : Fin 3} : ¬ leSet (T.pairSet i) (T.topGSet i) := by
  intro hle
  have h := hle (T.w (cycNext i)) (by simp [pairSet])
  simp [topGSet, T.g_disj_w, T.w_ne (cycNext_ne i)] at h

theorem low_not_le_pair {i : Fin 3} {c t : Nat} (hc : c < T.numParts i) :
    ¬ leSet (T.lowSet i c t) (T.pairSet i) := by
  intro hle
  rcases T.core_clean i c hc with ⟨x, hpx, hnl, _⟩
  have h := hle x (T.low_mem_true hpx hnl)
  simp [pairSet, T.g_elem_ne_w (T.part_sub_g i c x hc hpx)] at h

theorem hi_not_le_pair {i : Fin 3} {c : Nat} {sub : List (Fin n)} (hc : c < T.numParts i) :
    ¬ leSet (T.hiSet i c sub) (T.pairSet i) := by
  intro hle
  rcases pick_two_other (T.numParts i) c (T.numParts_ge3 i) hc with ⟨c1, _, hc1, _, hne, _, _⟩
  rcases T.core_clean i c1 hc1 with ⟨x, hpx, _, _⟩
  have h := hle x (T.hi_mem_other_part hc1 hc hne hpx)
  simp [pairSet, T.g_elem_ne_w (T.part_sub_g i c1 x hc1 hpx)] at h

theorem topG_not_le_pair {i : Fin 3} : ¬ leSet (T.topGSet i) (T.pairSet i) := by
  intro hle
  rcases T.core_clean i 0 (by have := T.numParts_ge3 i; omega) with ⟨x, hpx, _, _⟩
  have hgx := T.part_sub_g i 0 x (by have := T.numParts_ge3 i; omega) hpx
  have h := hle x (by simp [topGSet, hgx])
  simp [pairSet, T.g_elem_ne_w hgx] at h

theorem topG_not_le_low {i : Fin 3} {c t : Nat} (hc : c < T.numParts i) :
    ¬ leSet (T.topGSet i) (T.lowSet i c t) := by
  intro hle
  rcases pick_two_other (T.numParts i) c (T.numParts_ge3 i) hc with ⟨c1, _, hc1, _, hne, _, _⟩
  rcases T.core_clean i c1 hc1 with ⟨x, hpx, _, _⟩
  have hgx := T.part_sub_g i c1 x hc1 hpx
  have h := hle x (by simp [topGSet, hgx])
  simp [lowSet, T.g_elem_ne_w hgx, T.part_false_of_ne hc1 hc hne hpx] at h

/-- Every single `F_i` is N+-free. -/
theorem fi_nplus_free {i : Fin 3} {a b c X Y : Fin n → Bool}
    (ha : T.MemFi i a) (hb : T.MemFi i b) (hc : T.MemFi i c)
    (hX : T.MemFi i X) (hY : T.MemFi i Y) : ¬ isNPlus a b c X Y := by
  intro hn
  rcases hn with ⟨haX, hbX, h_cX, h_cY, haY, hbY, hXY, hab, hac, hbc⟩
  cases hX with
  | pair =>
    cases ha with
    | low c1 t1 hc1 _ => exact T.low_not_le_pair hc1 haX.1
    | hi c1 s1 hc1 _ => exact T.hi_not_le_pair hc1 haX.1
    | pair => exact haX.2 (leSet_refl _)
    | topG => exact T.topG_not_le_pair haX.1
  | low cX tX hcX _ =>
    have in_chain : ∀ {u : Fin n → Bool}, T.MemFi i u → leSet u (T.lowSet i cX tX) → ∃ t, u = T.lowSet i cX t := by
      intro u hu hle
      cases hu with
      | low cu tu hcu _ =>
        have heq := T.low_le_low_eq_c hcu hcX hle
        subst heq; exact ⟨tu, rfl⟩
      | hi _ _ _ _ => exact absurd hle (T.hi_not_le_low hcX)
      | pair => exact absurd hle (T.pair_not_le_low hcX)
      | topG => exact absurd hle (T.topG_not_le_low hcX)
    rcases in_chain ha haX.1 with ⟨ta, rfl⟩
    rcases in_chain hb hbX.1 with ⟨tb, rfl⟩
    rcases T.low_chain_comp (i := i) (c := cX) (t1 := ta) (t2 := tb) with h1 | h2
    · exact hab.1 h1
    · exact hab.2 h2
  | topG =>
    cases hY with
    | topG => exact hXY.1 (leSet_refl _)
    | pair =>
      cases hc with
      | low c1 t1 hc1 _ => exact T.low_not_le_pair hc1 h_cY.1
      | hi c1 s1 hc1 _ => exact T.hi_not_le_pair hc1 h_cY.1
      | pair => exact h_cY.2 (leSet_refl _)
      | topG => exact T.topG_not_le_pair h_cY.1
    | low cY tY hcY _ =>
      exact hXY.2 (T.low_le_topG hcY)
    | hi cY subY hcY hsY =>
      have in_cY_lt : ∀ {u : Fin n → Bool}, T.MemFi i u → ltSet u (T.topGSet i) → ¬ leSet u (T.hiSet i cY subY) →
          ∃ t, u = T.lowSet i cY t := by
        intro u hu hlt hnl
        cases hu with
        | low cu tu hcu _ =>
          by_cases heq : cu = cY
          · subst heq; exact ⟨tu, rfl⟩
          · exact absurd (T.low_le_hi_of_ne hcu hcY heq) hnl
        | hi _ _ _ _ => exact absurd hlt.1 T.hi_not_le_topG
        | pair => exact absurd hlt.1 T.pair_not_le_topG
        | topG => exact absurd (leSet_refl _) hlt.2
      rcases in_cY_lt ha haX haY.1 with ⟨ta, rfl⟩
      rcases in_cY_lt hb hbX hbY.1 with ⟨tb, rfl⟩
      rcases T.low_chain_comp (i := i) (c := cY) (t1 := ta) (t2 := tb) with h1 | h2
      · exact hab.1 h1
      · exact hab.2 h2
  | hi cX subX hcX hsX =>
    cases hY with
    | pair => exact hXY.2 T.pair_le_hi
    | low cY tY hcY _ =>
      cases hc with
      | hi _ _ _ _ => exact absurd h_cY.1 (T.hi_not_le_low hcY)
      | pair => exact absurd h_cY.1 (T.pair_not_le_low hcY)
      | topG => exact absurd h_cY.1 (T.topG_not_le_low hcY)
      | low cc tc hcc _ =>
        have hcc_eq := T.low_le_low_eq_c hcc hcY h_cY.1
        subst hcc_eq
        by_cases heq : cc = cX
        · subst heq; exact T.low_not_le_hi_same hcX hsX h_cX.1
        · exact hXY.2 (fun x hx => by
            simp only [lowSet, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hx
            rcases hx with ⟨hpx, _⟩ | rfl
            · exact T.hi_mem_other_part hcc hcX heq hpx
            · simp [hiSet])
    | topG =>
      have c_is_low : ∃ cc tc, cc < T.numParts i ∧ cc ≠ cX ∧ c = T.lowSet i cc tc := by
        cases hc with
        | low cc tc hcc _ =>
          by_cases heq : cc = cX
          · subst heq; exact absurd h_cX.1 (T.low_not_le_hi_same hcX hsX)
          · exact ⟨cc, tc, hcc, heq, rfl⟩
        | hi _ _ _ _ => exact absurd h_cY.1 T.hi_not_le_topG
        | pair => exact absurd h_cY.1 T.pair_not_le_topG
        | topG => exact absurd (leSet_refl _) h_cY.2
      rcases c_is_low with ⟨cc, tc, hcc, hne, rfl⟩
      have ab_not_both_pair : a ≠ T.pairSet i ∨ b ≠ T.pairSet i := by
        by_cases hap : a = T.pairSet i
        · right; intro hbp; rw [hap, hbp] at hab; exact hab.1 (leSet_refl _)
        · left; exact hap
      have u_hi_same : ∀ {u : Fin n → Bool}, T.MemFi i u → ltSet u (T.hiSet i cX subX) →
          ¬ leSet u (T.topGSet i) → u ≠ T.pairSet i → ∃ s, u = T.hiSet i cX s := by
        intro u hu hlt hnt hnp
        cases hu with
        | low cu tu hcu _ => exact absurd (T.low_le_topG hcu) hnt
        | topG => exact absurd hnt (fun f => f (leSet_refl _))
        | pair => exact absurd rfl hnp
        | hi cu su hcu hsu =>
          by_cases heq : cu = cX
          · subst heq; exact ⟨su, rfl⟩
          · exact absurd hlt.1 (T.hi_not_le_hi_of_ne hcu hcX heq hsX)
      rcases ab_not_both_pair with hap | hbp
      · rcases u_hi_same ha haX haY.1 hap with ⟨sa, rfl⟩
        exact hac.2 (T.low_le_hi_of_ne hcc hcX hne)
      · rcases u_hi_same hb hbX hbY.1 hbp with ⟨sb, rfl⟩
        exact hbc.2 (T.low_le_hi_of_ne hcc hcX hne)
    | hi cY subY hcY hsY =>
      by_cases hXYc : cX = cY
      · subst hXYc
        have ab_in_hi : ∀ {u : Fin n → Bool}, T.MemFi i u → ltSet u (T.hiSet i cX subX) → ¬ leSet u (T.hiSet i cX subY) →
            ∃ s ∈ sublists (T.hiEx i cX), u = T.hiSet i cX s := by
          intro u hu hlt hnl
          cases hu with
          | pair => exact absurd T.pair_le_hi hnl
          | topG => exact absurd hlt.1 (T.topG_not_le_hi hcX hsX)
          | low cu tu hcu _ =>
            by_cases heq : cu = cX
            · subst heq; exact absurd hlt.1 (T.low_not_le_hi_same hcX hsX)
            · exact absurd (T.low_le_hi_of_ne hcu hcX heq) hnl
          | hi cu su hcu hsu =>
            by_cases heq : cu = cX
            · subst heq; exact ⟨su, hsu, rfl⟩
            · exact absurd hlt.1 (T.hi_not_le_hi_of_ne hcu hcX heq hsX)
        rcases ab_in_hi ha haX haY.1 with ⟨sa, hsa, rfl⟩
        rcases ab_in_hi hb hbX hbY.1 with ⟨sb, hsb, rfl⟩
        have c_in_hi : ∃ sc ∈ sublists (T.hiEx i cX), c = T.hiSet i cX sc := by
          cases hc with
          | pair => exact absurd T.pair_le_hi hac.2
          | topG => exact absurd h_cX.1 (T.topG_not_le_hi hcX hsX)
          | low cc tc hcc _ =>
            by_cases heq : cc = cX
            · subst heq; exact absurd h_cX.1 (T.low_not_le_hi_same hcX hsX)
            · exact absurd (T.low_le_hi_of_ne hcc hcX heq) hac.2
          | hi cc sc hcc hsc =>
            by_cases heq : cc = cX
            · subst heq; exact ⟨sc, hsc, rfl⟩
            · exact absurd h_cX.1 (T.hi_not_le_hi_of_ne hcc hcX heq hsX)
        rcases c_in_hi with ⟨sc, hsc, rfl⟩
        have iff_sub : ∀ {p q : List (Fin n)}, p ∈ sublists (T.hiEx i cX) → q ∈ sublists (T.hiEx i cX) →
            (leSet (T.hiSet i cX p) (T.hiSet i cX q) ↔ ∀ z, z ∈ p → z ∈ q) :=
          fun hp hq => T.hi_le_hi_same_iff hcX hp hq
        exact no_nplus_in_sublists_le2 (T.hiEx_len_le2 i cX hcX) hsa hsb hsc hsX hsY
          ((iff_sub hsa hsX).mp haX.1) ((iff_sub hsb hsX).mp hbX.1)
          ((iff_sub hsc hsX).mp h_cX.1) ((iff_sub hsc hsY).mp h_cY.1)
          (fun h => hab.1 ((iff_sub hsa hsb).mpr h)) (fun h => hab.2 ((iff_sub hsb hsa).mpr h))
          (fun h => hac.1 ((iff_sub hsa hsc).mpr h)) (fun h => hac.2 ((iff_sub hsc hsa).mpr h))
          (fun h => hbc.1 ((iff_sub hsb hsc).mpr h)) (fun h => hbc.2 ((iff_sub hsc hsb).mpr h))
          (fun h => haY.1 ((iff_sub hsa hsY).mpr h)) (fun h => hbY.1 ((iff_sub hsb hsY).mpr h))
          (fun h => hXY.1 ((iff_sub hsX hsY).mpr h)) (fun h => hXY.2 ((iff_sub hsY hsX).mpr h))
      · have c_kind : c = T.pairSet i ∨ ∃ cc tc, cc < T.numParts i ∧ cc ≠ cX ∧ cc ≠ cY ∧ c = T.lowSet i cc tc := by
          cases hc with
          | pair => exact Or.inl rfl
          | topG => exact absurd h_cX.1 (T.topG_not_le_hi hcX hsX)
          | low cc tc hcc _ =>
            by_cases h1 : cc = cX
            · subst h1; exact absurd h_cX.1 (T.low_not_le_hi_same hcX hsX)
            · by_cases h2 : cc = cY
              · subst h2; exact absurd h_cY.1 (T.low_not_le_hi_same hcY hsY)
              · exact Or.inr ⟨cc, tc, hcc, h1, h2, rfl⟩
          | hi cc sc hcc _ =>
            by_cases h1 : cc = cX
            · subst h1; exact absurd h_cY.1 (T.hi_not_le_hi_of_ne hcX hcY hXYc hsY)
            · exact absurd h_cX.1 (T.hi_not_le_hi_of_ne hcc hcX h1 hsX)
        have c_below_hiX : ∀ su, leSet c (T.hiSet i cX su) := by
          rcases c_kind with rfl | ⟨cc, tc, hcc, hneX, _, rfl⟩
          · intro su; exact T.pair_le_hi
          · intro su; exact T.low_le_hi_of_ne hcc hcX hneX
        have ab_is_low_cY : ∀ {u : Fin n → Bool}, T.MemFi i u → ltSet u (T.hiSet i cX subX) →
            ¬ leSet u (T.hiSet i cY subY) → ¬ leSet c u → ∃ t, u = T.lowSet i cY t := by
          intro u hu hlt hnl hnc
          cases hu with
          | pair => exact absurd T.pair_le_hi hnl
          | topG => exact absurd hlt.1 (T.topG_not_le_hi hcX hsX)
          | hi cu su hcu _ =>
            by_cases h1 : cu = cX
            · subst h1; exact absurd (c_below_hiX su) hnc
            · exact absurd hlt.1 (T.hi_not_le_hi_of_ne hcu hcX h1 hsX)
          | low cu tu hcu _ =>
            by_cases h2 : cu = cY
            · subst h2; exact ⟨tu, rfl⟩
            · exact absurd (T.low_le_hi_of_ne hcu hcY h2) hnl
        rcases ab_is_low_cY ha haX haY.1 hac.2 with ⟨ta, rfl⟩
        rcases ab_is_low_cY hb hbX hbY.1 hbc.2 with ⟨tb, rfl⟩
        rcases T.low_chain_comp (i := i) (c := cY) (t1 := ta) (t2 := tb) with h1 | h2
        · exact hab.1 h1
        · exact hab.2 h2

theorem empty_not_nplus {a b c X Y : Fin n → Bool}
    (h : isNPlus a b c X Y) :
    a ≠ emptySet n ∧ b ≠ emptySet n ∧ c ≠ emptySet n ∧ X ≠ emptySet n ∧ Y ≠ emptySet n := by
  have ne_emp : ∀ {u v : Fin n → Bool}, ¬ leSet u v → u ≠ emptySet n := by
    intro u v hnl heq; subst heq; apply hnl; intro x hx; simp [emptySet] at hx
  exact ⟨ne_emp h.2.2.2.2.1.1, ne_emp h.2.2.2.2.2.1.1, ne_emp h.2.2.2.2.2.2.2.2.1.2,
         ne_emp h.2.2.2.2.2.2.1.1, ne_emp h.2.2.2.2.2.2.1.2⟩

theorem full_not_nplus {a b c X Y : Fin n → Bool}
    (h : isNPlus a b c X Y) :
    a ≠ fullSet n ∧ b ≠ fullSet n ∧ c ≠ fullSet n ∧ X ≠ fullSet n ∧ Y ≠ fullSet n := by
  have ne_full : ∀ {u v : Fin n → Bool}, ¬ leSet v u → u ≠ fullSet n := by
    intro u v hnl heq; subst heq; apply hnl; intro _ _; rfl
  exact ⟨ne_full h.2.2.2.2.1.2, ne_full h.2.2.2.2.2.1.2, ne_full h.2.2.2.2.2.2.2.2.1.1,
         ne_full h.2.2.2.2.2.2.1.2, ne_full h.2.2.2.2.2.2.1.1⟩

/-- `T.family` is N+-free. -/
theorem family_nplus_free : isNPlusFree T.family := by
  intro a b c X Y ha hb hc hX hY hn
  have hne := empty_not_nplus hn
  have hnf := full_not_nplus hn
  have strip : ∀ {u : Fin n → Bool}, u ∈ T.family → u ≠ emptySet n → u ≠ fullSet n →
      ∃ i : Fin 3, T.MemFi i u := by
    intro u hu he hf
    rw [T.mem_family_iff] at hu
    rcases hu with rfl | rfl | h0 | h1 | h2
    · exact absurd rfl he
    · exact absurd rfl hf
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
  rcases strip ha hne.1 hnf.1 with ⟨ia, hia⟩
  rcases strip hb hne.2.1 hnf.2.1 with ⟨ib, hib⟩
  rcases strip hc hne.2.2.1 hnf.2.2.1 with ⟨ic, hic⟩
  rcases strip hX hne.2.2.2.1 hnf.2.2.2.1 with ⟨iX, hiX⟩
  rcases strip hY hne.2.2.2.2 hnf.2.2.2.2 with ⟨iY, hiY⟩
  have eq_of_le : ∀ {i j : Fin 3} {u v : Fin n → Bool}, T.MemFi i u → T.MemFi j v → leSet u v → i = j := by
    intro i j u v hu hv hle
    by_cases h : i = j
    · exact h
    · exact absurd hle (T.cross_not_le h hu hv)
  have h1 : ia = iX := eq_of_le hia hiX hn.1.1
  have h2 : ib = iX := eq_of_le hib hiX hn.2.1.1
  have h3 : ic = iX := eq_of_le hic hiX hn.2.2.1.1
  have h4 : ic = iY := eq_of_le hic hiY hn.2.2.2.1.1
  subst h1; subst h2; subst h3; subst h4
  exact T.fi_nplus_free hia hib hic hiX hiY hn

/-! ## Section 3b: Saturation proof (`T.family_nplus_saturated`) -/

theorem mem_family_of_memFi {i : Fin 3} {A : Fin n → Bool} (hA : T.MemFi i A) : A ∈ T.family := by
  rw [T.mem_family_iff]
  match i, hA with
  | ⟨0, _⟩, h => exact Or.inr (Or.inr (Or.inl h))
  | ⟨1, _⟩, h => exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  | ⟨2, _⟩, h => exact Or.inr (Or.inr (Or.inr (Or.inr h)))

theorem mem_cons_of_Fi {i : Fin 3} {Z A : Fin n → Bool} (hA : T.MemFi i A) :
    A ∈ (Z :: T.family) :=
  List.mem_cons_of_mem Z (T.mem_family_of_memFi hA)

theorem empty_mem_family : emptySet n ∈ T.family :=
  T.mem_family_iff.mpr (Or.inl rfl)

theorem full_mem_family : fullSet n ∈ T.family :=
  T.mem_family_iff.mpr (Or.inr (Or.inl rfl))

theorem low0_has_w (i : Fin 3) (c : Nat) : T.lowSet i c 0 (T.w i) = true :=
  T.low_mem_wi i c 0

theorem low0_mem_part {i : Fin 3} {c : Nat} {x : Fin n} :
    T.lowSet i c 0 x = true ↔ T.part i c x = true ∨ x = T.w i := by
  simp [lowSet]

theorem hi_nil_eq {i : Fin 3} {c : Nat} {x : Fin n} :
    T.hiSet i c [] x = true ↔ (T.g x = true ∧ T.part i c x = false) ∨ x = T.w i ∨ x = T.w (cycNext i) := by
  simp [hiSet, or_assoc]

theorem nil_mem_sublists {α : Type} (xs : List α) : [] ∈ sublists xs := by
  induction xs with
  | nil => simp [sublists]
  | cons _ _ ih => simp [sublists, ih]

theorem Z_not_eq_mem {Z A : Fin n → Bool} (hnot : ¬ ∃ B ∈ T.family, SetEq Z B) (hA : A ∈ T.family) :
    ¬ SetEq Z A :=
  fun heq => hnot ⟨A, hA, heq⟩

/-- Lower-liftable membership: `A` is `Z`, a `lowSet`, or a `pairSet`. -/
def LowMem (Z A : Fin n → Bool) : Prop :=
  A = Z ∨ ∃ i, (∃ c t, c < T.numParts i ∧ t ≤ (T.lowEx i c).length ∧ A = T.lowSet i c t) ∨ A = T.pairSet i

/-- Upper-liftable membership: `A` is `Z`, a `hiSet`, or a `topGSet`. -/
def HiMem (Z A : Fin n → Bool) : Prop :=
  A = Z ∨ ∃ i, (∃ c sub, c < T.numParts i ∧ sub ∈ sublists (T.hiEx i c) ∧ A = T.hiSet i c sub) ∨ A = T.topGSet i

def PolarSat (Z : Fin n → Bool) : Prop :=
  ∃ a b c X Y,
    T.LowMem Z a ∧ T.LowMem Z b ∧ T.LowMem Z c ∧
    T.HiMem Z X ∧ T.HiMem Z Y ∧ isNPlus a b c X Y

theorem lowMem_to_mem_cons {Z A : Fin n → Bool} (h : T.LowMem Z A) : A ∈ (Z :: T.family) := by
  rcases h with rfl | ⟨i, ⟨c, t, hc, ht, rfl⟩ | rfl⟩
  · exact List.mem_cons_self ..
  · exact T.mem_cons_of_Fi (MemFi.low c t hc ht)
  · exact T.mem_cons_of_Fi MemFi.pair

theorem hiMem_to_mem_cons {Z A : Fin n → Bool} (h : T.HiMem Z A) : A ∈ (Z :: T.family) := by
  rcases h with rfl | ⟨i, ⟨c, sub, hc, hs, rfl⟩ | rfl⟩
  · exact List.mem_cons_self ..
  · exact T.mem_cons_of_Fi (MemFi.hi c sub hc hs)
  · exact T.mem_cons_of_Fi MemFi.topG

/-- Case 1: Z misses all three elements of W = {w0, w1, w2}. -/
theorem sat_case1 {Z : Fin n → Bool} (hnot : ¬ ∃ B ∈ T.family, SetEq Z B)
    (hw0 : Z (T.w 0) = false) (hw1 : Z (T.w 1) = false) (hw2 : Z (T.w 2) = false) :
    T.PolarSat Z := by
  have hZne : ∃ x, Z x = true := by
    rcases exists_fin_of_not_forall (P := fun x => !Z x) (fun hall => by
      apply T.Z_not_eq_mem hnot T.empty_mem_family
      intro x; have := hall x; cases hzx : Z x <;> simp_all [emptySet]) with ⟨x, hx⟩
    exact ⟨x, by cases hzx : Z x <;> simp_all⟩
  rcases hZne with ⟨z0, hz0⟩
  have hgz0 : T.g z0 = true := by
    rcases T.g_cover z0 with hg | h0 | h1 | h2
    · exact hg
    · subst h0; rw [hw0] at hz0; cases hz0
    · subst h1; rw [hw1] at hz0; cases hz0
    · subst h2; rw [hw2] at hz0; cases hz0
  rcases T.part_cover 0 z0 hgz0 with ⟨c0, hc0, hpz0⟩
  rcases pick_two_other (T.numParts 0) c0 (T.numParts_ge3 0) hc0 with ⟨c1, c2, hc1, hc2, h10, h20, h12⟩
  let A := T.lowSet 0 c1 0
  let B := T.lowSet 0 c2 0
  let X := T.topGSet 0
  let Y := T.topGSet 1
  rcases T.core_clean 0 c1 hc1 with ⟨x1, hx1, _, _⟩
  rcases T.core_clean 0 c2 hc2 with ⟨x2, hx2, _, _⟩
  have hZ_sub_g : ∀ x, Z x = true → T.g x = true := by
    intro x hx
    rcases T.g_cover x with hg | h0 | h1 | h2
    · exact hg
    · subst h0; rw [hw0] at hx; cases hx
    · subst h1; rw [hw1] at hx; cases hx
    · subst h2; rw [hw2] at hx; cases hx
  have hZ_not_part : ∀ {c}, c < T.numParts 0 → c ≠ c0 → ¬ leSet Z (T.lowSet 0 c 0) := by
    intro c hc hne hle
    have h := hle z0 hz0
    simp [lowSet, T.g_elem_ne_w hgz0, T.part_false_of_ne hc0 hc hne.symm hpz0] at h
  have hlow_not_Z : ∀ c, ¬ leSet (T.lowSet 0 c 0) Z := by
    intro c hle
    have h := hle (T.w 0) (T.low0_has_w 0 c)
    rw [hw0] at h; cases h
  refine ⟨A, B, Z, X, Y,
    Or.inr ⟨0, Or.inl ⟨c1, 0, hc1, Nat.zero_le _, rfl⟩⟩,
    Or.inr ⟨0, Or.inl ⟨c2, 0, hc2, Nat.zero_le _, rfl⟩⟩,
    Or.inl rfl,
    Or.inr ⟨0, Or.inr rfl⟩,
    Or.inr ⟨1, Or.inr rfl⟩, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ltSet_of_le_witness (T.low_le_topG hc1) x2 (by simp [X, topGSet, T.part_sub_g 0 c2 x2 hc2 hx2])
      (by simp [A, lowSet, T.part_false_of_ne hc2 hc1 h12.symm hx2, T.g_elem_ne_w (T.part_sub_g 0 c2 x2 hc2 hx2)])
  · exact ltSet_of_le_witness (T.low_le_topG hc2) x1 (by simp [X, topGSet, T.part_sub_g 0 c1 x1 hc1 hx1])
      (by simp [B, lowSet, T.part_false_of_ne hc1 hc2 h12 hx1, T.g_elem_ne_w (T.part_sub_g 0 c1 x1 hc1 hx1)])
  · exact ltSet_of_le_witness (fun x hx => by simp [X, topGSet, hZ_sub_g x hx]) (T.w 0) (by simp [X, topGSet]) hw0
  · exact ltSet_of_le_witness (fun x hx => by simp [Y, topGSet, hZ_sub_g x hx]) (T.w 1) (by simp [Y, topGSet]) hw1
  · exact T.cross_inc (by decide : (0 : Fin 3) ≠ 1) (MemFi.low c1 0 hc1 (Nat.zero_le _)) MemFi.topG
  · exact T.cross_inc (by decide : (0 : Fin 3) ≠ 1) (MemFi.low c2 0 hc2 (Nat.zero_le _)) MemFi.topG
  · exact T.cross_inc (by decide : (0 : Fin 3) ≠ 1) MemFi.topG MemFi.topG
  · exact incSet_of_witness x1 (by simp [A, lowSet, hx1])
      (by simp [B, lowSet, T.part_false_of_ne hc1 hc2 h12 hx1, T.g_elem_ne_w (T.part_sub_g 0 c1 x1 hc1 hx1)])
      x2 (by simp [B, lowSet, hx2])
      (by simp [A, lowSet, T.part_false_of_ne hc2 hc1 h12.symm hx2, T.g_elem_ne_w (T.part_sub_g 0 c2 x2 hc2 hx2)])
  · exact ⟨hlow_not_Z c1, hZ_not_part hc1 h10⟩
  · exact ⟨hlow_not_Z c2, hZ_not_part hc2 h20⟩

/-- Case 2: Z hits W in exactly one element `w i`. -/
theorem sat_case2 {i : Fin 3} {Z : Fin n → Bool} (hnot : ¬ ∃ B ∈ T.family, SetEq Z B)
    (hwi : Z (T.w i) = true)
    (hwn : Z (T.w (cycNext i)) = false)
    (hwp : Z (T.w (cycPrev i)) = false) :
    T.PolarSat Z := by
  have hZ_g_or_wi : ∀ x, Z x = true → T.g x = true ∨ x = T.w i := by
    intro x hx
    rcases T.g_cover x with hg | h0 | h1 | h2
    · exact Or.inl hg
    · have : x = T.w i := by
        rcases fin3_cases i 0 with h | h | h
        · rw [h0, h]
        · exfalso; subst h0; rw [← h] at hwn; rw [hwn] at hx; cases hx
        · exfalso; subst h0; rw [← h] at hwp; rw [hwp] at hx; cases hx
      exact Or.inr this
    · have : x = T.w i := by
        rcases fin3_cases i 1 with h | h | h
        · rw [h1, h]
        · exfalso; subst h1; rw [← h] at hwn; rw [hwn] at hx; cases hx
        · exfalso; subst h1; rw [← h] at hwp; rw [hwp] at hx; cases hx
      exact Or.inr this
    · have : x = T.w i := by
        rcases fin3_cases i 2 with h | h | h
        · rw [h2, h]
        · exfalso; subst h2; rw [← h] at hwn; rw [hwn] at hx; cases hx
        · exfalso; subst h2; rw [← h] at hwp; rw [hwp] at hx; cases hx
      exact Or.inr this
  have hZ_le_topG : leSet Z (T.topGSet i) := fun x hx => by
    simp only [topGSet, Bool.or_eq_true, decide_eq_true_eq]
    exact hZ_g_or_wi x hx
  have hZ_ne_topG : ¬ SetEq Z (T.topGSet i) :=
    T.Z_not_eq_mem hnot (T.mem_family_iff.mpr (by
      cases i with | mk v hv => match v with
      | 0 => exact Or.inr (Or.inr (Or.inl MemFi.topG))
      | 1 => exact Or.inr (Or.inr (Or.inr (Or.inl MemFi.topG)))
      | 2 => exact Or.inr (Or.inr (Or.inr (Or.inr MemFi.topG)))))
  have hZ_lt_topG : ltSet Z (T.topGSet i) := by
    refine ⟨hZ_le_topG, fun hle => hZ_ne_topG (fun x => ?_)⟩
    cases hz : Z x
    · cases ht : T.topGSet i x
      · rfl
      · have := hle x ht; rw [hz] at this; cases this
    · exact (hZ_le_topG x hz).symm
  -- Check whether Z contains any g-element.
  by_cases hZg : ∃ x, T.g x = true ∧ Z x = true
  · -- Check whether some part c satisfies Z ∩ g ⊆ part i c.
    by_cases hInOne : ∃ c, c < T.numParts i ∧ ∀ x, T.g x = true → Z x = true → T.part i c x = true
    · rcases hInOne with ⟨c, hc, hsub⟩
      -- Note Z ∩ g is a proper subset of part i c (since Z ≠ lowSet i c 0).
      have hZ_ne_low0 : ¬ SetEq Z (T.lowSet i c 0) :=
        T.Z_not_eq_mem hnot (T.mem_family_iff.mpr (by
          cases i with | mk v hv => match v with
          | 0 => exact Or.inr (Or.inr (Or.inl (MemFi.low c 0 hc (Nat.zero_le _))))
          | 1 => exact Or.inr (Or.inr (Or.inr (Or.inl (MemFi.low c 0 hc (Nat.zero_le _)))))
          | 2 => exact Or.inr (Or.inr (Or.inr (Or.inr (MemFi.low c 0 hc (Nat.zero_le _)))))))
      have hmiss : ∃ y, T.part i c y = true ∧ Z y = false := by
        apply Classical.byContradiction
        intro hnm
        apply hZ_ne_low0
        intro x
        cases hz : Z x
        · cases hl : T.lowSet i c 0 x
          · rfl
          · rw [T.low0_mem_part] at hl
            rcases hl with hp | rfl
            · exact absurd ⟨x, hp, hz⟩ hnm
            · rw [hwi] at hz; cases hz
        · rcases hZ_g_or_wi x hz with hg | rfl
          · simp [lowSet, hsub x hg hz]
          · simp [lowSet]
      rcases hmiss with ⟨y0, hy0p, hy0z⟩
      rcases T.part_cover (cycPrev i) y0 (T.part_sub_g i c y0 hc hy0p) with ⟨d, hd, hy0d⟩
      -- Subcase 2b: some cell d of cycPrev i in part i c is completely disjoint from Z.
      by_cases hEmptyCell : ∃ d', d' < T.numParts (cycPrev i) ∧
          ∀ x, T.part i c x = true → T.part (cycPrev i) d' x = true → Z x = false
      · rcases hEmptyCell with ⟨d', hd', hd'empty⟩
        rcases pick_two_other (T.numParts i) c (T.numParts_ge3 i) hc with ⟨b1, b2, hb1, hb2, hb1c, hb2c, hb12⟩
        rcases hZg with ⟨z0, hgz0, hz0⟩
        have hz0c : T.part i c z0 = true := hsub z0 hgz0 hz0
        rcases T.core_clean i b1 hb1 with ⟨x1, hx1, _, _⟩
        rcases T.core_clean i b2 hb2 with ⟨x2, hx2, _, _⟩
        have hZ_le_Y : leSet Z (T.hiSet (cycPrev i) d' []) := by
          intro x hx
          rw [T.hi_nil_eq]
          rcases hZ_g_or_wi x hx with hg | rfl
          · left
            refine ⟨hg, ?_⟩
            cases hh : T.part (cycPrev i) d' x
            · rfl
            · have := hd'empty x (hsub x hg hx) hh; rw [hx] at this; cases this
          · right; right; rw [cycNext_prev]
        have hY_not_Z : ¬ leSet (T.hiSet (cycPrev i) d' []) Z := by
          intro hle
          have h := hle (T.w (cycPrev i)) (by simp [hiSet])
          rw [hwp] at h; cases h
        have hlow_inc_Z : ∀ {b}, b < T.numParts i → b ≠ c → incSet (T.lowSet i b 0) Z := by
          intro b hb hne
          rcases T.core_clean i b hb with ⟨xb, hxb, _, _⟩
          exact incSet_of_witness xb (by simp [lowSet, hxb])
            (by cases hh : Z xb; rfl; exact absurd (T.part_disj i b c xb hb hc hxb (hsub xb (T.part_sub_g i b xb hb hxb) hh)) hne)
            z0 hz0 (by simp [lowSet, T.part_false_of_ne hc hb hne.symm hz0c, T.g_elem_ne_w hgz0])
        have hne_prev : i ≠ cycPrev i := (cycPrev_ne i).symm
        refine ⟨T.lowSet i b1 0, T.lowSet i b2 0, Z, T.topGSet i, T.hiSet (cycPrev i) d' [],
          Or.inr ⟨i, Or.inl ⟨b1, 0, hb1, Nat.zero_le _, rfl⟩⟩,
          Or.inr ⟨i, Or.inl ⟨b2, 0, hb2, Nat.zero_le _, rfl⟩⟩,
          Or.inl rfl,
          Or.inr ⟨i, Or.inr rfl⟩,
          Or.inr ⟨cycPrev i, Or.inl ⟨d', [], hd', nil_mem_sublists _, rfl⟩⟩, ?_⟩
        refine ⟨ltSet_of_le_witness (T.low_le_topG hb1) x2 (by simp [topGSet, T.part_sub_g i b2 x2 hb2 hx2])
                  (by simp [lowSet, T.part_false_of_ne hb2 hb1 hb12.symm hx2, T.g_elem_ne_w (T.part_sub_g i b2 x2 hb2 hx2)]),
                ltSet_of_le_witness (T.low_le_topG hb2) x1 (by simp [topGSet, T.part_sub_g i b1 x1 hb1 hx1])
                  (by simp [lowSet, T.part_false_of_ne hb1 hb2 hb12 hx1, T.g_elem_ne_w (T.part_sub_g i b1 x1 hb1 hx1)]),
                hZ_lt_topG, ⟨hZ_le_Y, hY_not_Z⟩,
          T.cross_inc hne_prev (MemFi.low b1 0 hb1 (Nat.zero_le _)) (MemFi.hi d' [] hd' (nil_mem_sublists _)),
          T.cross_inc hne_prev (MemFi.low b2 0 hb2 (Nat.zero_le _)) (MemFi.hi d' [] hd' (nil_mem_sublists _)),
          T.cross_inc hne_prev MemFi.topG (MemFi.hi d' [] hd' (nil_mem_sublists _)),
          incSet_of_witness x1 (by simp [lowSet, hx1])
            (by simp [lowSet, T.part_false_of_ne hb1 hb2 hb12 hx1, T.g_elem_ne_w (T.part_sub_g i b1 x1 hb1 hx1)])
            x2 (by simp [lowSet, hx2])
            (by simp [lowSet, T.part_false_of_ne hb2 hb1 hb12.symm hx2, T.g_elem_ne_w (T.part_sub_g i b2 x2 hb2 hx2)]),
          hlow_inc_Z hb1 hb1c, hlow_inc_Z hb2 hb2c⟩
      · -- Subcase 2c: Z hits every cell of part i c! Use `find_first_good` on `lowEx i c`!
        have hhits : ∀ d', d' < T.numParts (cycPrev i) →
            ∃ x, T.part i c x = true ∧ T.part (cycPrev i) d' x = true ∧ Z x = true := by
          intro d' hd'
          apply Classical.byContradiction
          intro hno
          apply hEmptyCell
          refine ⟨d', hd', fun x hxp hxd => ?_⟩
          cases hzx : Z x
          · rfl
          · exact absurd ⟨x, hxp, hxd, hzx⟩ hno
        have hnot_all_low : ∃ x, T.part i c x = true ∧ Z x = true ∧ x ∈ (T.lowEx i c) := by
          apply Classical.byContradiction
          intro hno
          have hZ_eq_last : SetEq Z (T.lowSet i c (T.lowEx i c).length) := by
            intro x
            cases hzx : Z x
            · cases hl : T.lowSet i c (T.lowEx i c).length x
              · rfl
              · simp only [lowSet, take_len_eq, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hl
                rcases hl with ⟨hxp, hnl⟩ | rfl
                · rw [elem_fin_false_iff] at hnl
                  rcases T.part_cover (cycPrev i) x (T.part_sub_g i c x hc hxp) with ⟨dx, hdx, hxdx⟩
                  rcases hhits dx hdx with ⟨x', hx'p, hx'dx, hzx'⟩
                  have hne : x ≠ x' := fun heq => by subst heq; rw [hzx] at hzx'; cases hzx'
                  rcases T.low_cover i c dx x x' hc hdx hxp hx'p hxdx hx'dx hne with hl1 | hl2
                  · exact absurd hl1 hnl
                  · exact absurd ⟨x', hx'p, hzx', hl2⟩ hno
                · rw [hwi] at hzx; cases hzx
            · rcases hZ_g_or_wi x hzx with hg | rfl
              · have hxp := hsub x hg hzx
                have hnl : x ∉ T.lowEx i c := fun hm => hno ⟨x, hxp, hzx, hm⟩
                simp [lowSet, hxp, hnl]
              · simp [lowSet]
          exact T.Z_not_eq_mem hnot (T.mem_family_iff.mpr (by
            cases i with | mk v hv => match v with
            | 0 => exact Or.inr (Or.inr (Or.inl (MemFi.low c (T.lowEx 0 c).length hc (Nat.le_refl _))))
            | 1 => exact Or.inr (Or.inr (Or.inr (Or.inl (MemFi.low c (T.lowEx 1 c).length hc (Nat.le_refl _)))))
            | 2 => exact Or.inr (Or.inr (Or.inr (Or.inr (MemFi.low c (T.lowEx 2 c).length hc (Nat.le_refl _))))))) hZ_eq_last
        rcases hnot_all_low with ⟨ex0, _, hzex0, hmex0⟩
        rcases find_first_good (T.lowEx i c) (fun x => !Z x) ⟨ex0, hmex0, by simp [hzex0]⟩ with
          ⟨t, e, ht, he_mem, hZe, htake_false, hstep⟩
        have hZe_true : Z e = true := by cases h : Z e <;> simp_all
        have hZ_ne_lowt : ¬ SetEq Z (T.lowSet i c t) :=
          T.Z_not_eq_mem hnot (T.mem_family_iff.mpr (by
            cases i with | mk v hv => match v with
            | 0 => exact Or.inr (Or.inr (Or.inl (MemFi.low c t hc (Nat.le_of_lt ht))))
            | 1 => exact Or.inr (Or.inr (Or.inr (Or.inl (MemFi.low c t hc (Nat.le_of_lt ht)))))
            | 2 => exact Or.inr (Or.inr (Or.inr (Or.inr (MemFi.low c t hc (Nat.le_of_lt ht)))))))
        have hex_y : ∃ y, T.part i c y = true ∧ y ∉ (T.lowEx i c).take t ∧ Z y = false := by
          apply Classical.byContradiction
          intro hno
          apply hZ_ne_lowt
          intro x
          cases hz : Z x
          · cases hl : T.lowSet i c t x
            · rfl
            · simp only [lowSet, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hl
              rcases hl with ⟨hxp, hnt⟩ | rfl
              · exact absurd ⟨x, hxp, elem_fin_false_iff.mp hnt, hz⟩ hno
              · rw [hwi] at hz; cases hz
          · rcases hZ_g_or_wi x hz with hg | rfl
            · have hxp := hsub x hg hz
              have hnt : x ∉ (T.lowEx i c).take t := fun hm => by
                have := htake_false x hm; simp [hz] at this
              simp [lowSet, hxp, hnt]
            · simp [lowSet]
        rcases hex_y with ⟨y, hyp, hynt, hZy⟩
        have hy_ne_e : y ≠ e := fun heq => by subst heq; rw [hZy] at hZe_true; cases hZe_true
        have hy_nt1 : y ∉ (T.lowEx i c).take (t + 1) := by
          rw [hstep y]; rintro (h1 | h2); exact hynt h1; exact hy_ne_e h2
        have he_t1 : e ∈ (T.lowEx i c).take (t + 1) := (hstep e).mpr (Or.inr rfl)
        let S := T.lowSet i c (t + 1)
        rcases pick_two_other (T.numParts i) c (T.numParts_ge3 i) hc with ⟨b, _, hb, _, hbc, _, _⟩
        rcases T.core_clean i b hb with ⟨xb, hxb, _, _⟩
        have hep : T.part i c e = true := T.lowEx_in_part i c e hc he_mem
        have heg : T.g e = true := T.part_sub_g i c e hc hep
        have hyg : T.g y = true := T.part_sub_g i c y hc hyp
        have hSt_in_F : T.MemFi i S := MemFi.low c (t + 1) hc (by omega)
        have hB_in_F : T.MemFi i (T.lowSet i b 0) := MemFi.low b 0 hb (Nat.zero_le _)
        have hY_in_F : T.MemFi i (T.hiSet i c []) := MemFi.hi c [] hc (nil_mem_sublists _)
        have hZ_inc_Y : incSet Z (T.hiSet i c []) :=
          incSet_of_witness e hZe_true (by simp [hiSet, hep, T.g_elem_ne_w heg])
            (T.w (cycNext i)) (by simp [hiSet]) hwn
        have hZ_inc_S : incSet Z S :=
          incSet_of_witness e hZe_true (by simp [S, lowSet, he_t1, T.g_elem_ne_w heg])
            y (by simp [S, lowSet, hyp, hy_nt1]) hZy
        have hZ_inc_B : incSet Z (T.lowSet i b 0) :=
          incSet_of_witness e hZe_true
            (by simp [lowSet, T.part_false_of_ne hc hb hbc.symm hep, T.g_elem_ne_w heg])
            xb (by simp [lowSet, hxb])
            (by cases hh : Z xb; rfl; exact absurd (T.part_disj i b c xb hb hc hxb (hsub xb (T.part_sub_g i b xb hb hxb) hh)) hbc)
        have hS_inc_B : incSet S (T.lowSet i b 0) :=
          incSet_of_witness y (by simp [S, lowSet, hyp, hy_nt1])
            (by simp [lowSet, T.part_false_of_ne hc hb hbc.symm hyp, T.g_elem_ne_w hyg])
            xb (by simp [lowSet, hxb])
            (by simp [S, lowSet, T.part_false_of_ne hb hc hbc hxb, T.g_elem_ne_w (T.part_sub_g i b xb hb hxb)])
        have hS_inc_Y : incSet S (T.hiSet i c []) :=
          incSet_of_witness y (by simp [S, lowSet, hyp, hy_nt1])
            (by simp [hiSet, hyp, T.g_elem_ne_w hyg])
            (T.w (cycNext i)) (by simp [hiSet]) (T.low_not_w_ne hc (cycNext_ne i))
        have hS_lt_X : ltSet S (T.topGSet i) :=
          ltSet_of_le_witness (T.low_le_topG hc) xb (by simp [topGSet, T.part_sub_g i b xb hb hxb])
            (by simp [S, lowSet, T.part_false_of_ne hb hc hbc hxb, T.g_elem_ne_w (T.part_sub_g i b xb hb hxb)])
        have hB_lt_X : ltSet (T.lowSet i b 0) (T.topGSet i) :=
          ltSet_of_le_witness (T.low_le_topG hb) e (by simp [topGSet, heg])
            (by simp [lowSet, T.part_false_of_ne hc hb hbc.symm hep, T.g_elem_ne_w heg])
        have hB_lt_Y : ltSet (T.lowSet i b 0) (T.hiSet i c []) :=
          ltSet_of_le_witness (T.low_le_hi_of_ne hb hc hbc) (T.w (cycNext i)) (by simp [hiSet])
            (T.low_not_w_ne hb (cycNext_ne i))
        have hX_inc_Y : incSet (T.topGSet i) (T.hiSet i c []) :=
          ⟨T.topG_not_le_hi hc (nil_mem_sublists _), T.hi_not_le_topG⟩
        exact ⟨Z, S, T.lowSet i b 0, T.topGSet i, T.hiSet i c [],
          Or.inl rfl,
          Or.inr ⟨i, Or.inl ⟨c, t + 1, hc, by omega, rfl⟩⟩,
          Or.inr ⟨i, Or.inl ⟨b, 0, hb, Nat.zero_le _, rfl⟩⟩,
          Or.inr ⟨i, Or.inr rfl⟩,
          Or.inr ⟨i, Or.inl ⟨c, [], hc, nil_mem_sublists _, rfl⟩⟩,
          ⟨hZ_lt_topG, hS_lt_X, hB_lt_X, hB_lt_Y, hZ_inc_Y, hS_inc_Y, hX_inc_Y, hZ_inc_S, hZ_inc_B, hS_inc_B⟩⟩
    · -- Z is NOT contained in any single part i c!
      -- Check whether some part i c is completely contained in Z.
      by_cases hHasFull : ∃ c, c < T.numParts i ∧ ∀ x, T.part i c x = true → Z x = true
      · -- Subcase 2e: part i c ⊆ Z, Z ≠ topGSet i.
        rcases hHasFull with ⟨c, hc, hcsub⟩
        have hex_miss : ∃ b z, b < T.numParts i ∧ b ≠ c ∧ T.part i b z = true ∧ Z z = false := by
          apply Classical.byContradiction
          intro hno
          apply hZ_ne_topG
          intro x
          cases hz : Z x
          · cases ht : T.topGSet i x
            · rfl
            · simp only [topGSet, Bool.or_eq_true, decide_eq_true_eq] at ht
              rcases ht with hg | rfl
              · rcases T.part_cover i x hg with ⟨b, hb, hxb⟩
                by_cases hbc : b = c
                · subst hbc; have := hcsub x hxb; rw [hz] at this; cases this
                · exact absurd ⟨b, x, hb, hbc, hxb, hz⟩ hno
              · rw [hwi] at hz; cases hz
          · exact (hZ_le_topG x hz).symm
        rcases hex_miss with ⟨b, zb, hb, hbc, hzb, hZzb⟩
        rcases T.core_clean i c hc with ⟨xc, hxc, _, _⟩
        have hpair_lt_Z : ltSet (T.pairSet i) Z → False := fun h => by
          have := h.1 (T.w (cycNext i)) (by simp [pairSet]); rw [hwn] at this; cases this
        -- Check whether some third part c' ∉ {c, b} meets Z!
        by_cases hThird : ∃ c' z, c' < T.numParts i ∧ c' ≠ c ∧ c' ≠ b ∧ T.part i c' z = true ∧ Z z = true
        · rcases hThird with ⟨c', zc', hc', hc'c, hc'b, hzc', hZzc'⟩
          have hgzc' := T.part_sub_g i c' zc' hc' hzc'
          have hgzb := T.part_sub_g i b zb hb hzb
          have hA_lt_Y : ltSet (T.lowSet i c 0) Z :=
            ltSet_of_le_witness (fun x hx => by
              rw [T.low0_mem_part] at hx; rcases hx with hp | rfl; exact hcsub x hp; exact hwi)
              zc' hZzc' (by simp [lowSet, T.part_false_of_ne hc' hc hc'c hzc', T.g_elem_ne_w hgzc'])
          have hA_lt_X : ltSet (T.lowSet i c 0) (T.hiSet i c' []) :=
            ltSet_of_le_witness (T.low_le_hi_of_ne hc hc' hc'c.symm) (T.w (cycNext i)) (by simp [hiSet])
              (T.low_not_w_ne hc (cycNext_ne i))
          have hB_lt_X : ltSet (T.lowSet i b 0) (T.hiSet i c' []) :=
            ltSet_of_le_witness (T.low_le_hi_of_ne hb hc' hc'b.symm) (T.w (cycNext i)) (by simp [hiSet])
              (T.low_not_w_ne hb (cycNext_ne i))
          have hP_lt_X : ltSet (T.pairSet i) (T.hiSet i c' []) :=
            ltSet_of_le_witness T.pair_le_hi xc (T.hi_mem_other_part hc hc' hc'c.symm hxc)
              (by simp [pairSet, T.g_elem_ne_w (T.part_sub_g i c xc hc hxc)])
          have hB_inc_Z : incSet (T.lowSet i b 0) Z :=
            incSet_of_witness zb (by simp [lowSet, hzb]) hZzb xc (hcsub xc hxc)
              (by simp [lowSet, T.part_false_of_ne hc hb hbc.symm hxc, T.g_elem_ne_w (T.part_sub_g i c xc hc hxc)])
          have hP_inc_Z : incSet (T.pairSet i) Z :=
            incSet_of_witness (T.w (cycNext i)) (by simp [pairSet]) hwn xc (hcsub xc hxc)
              (by simp [pairSet, T.g_elem_ne_w (T.part_sub_g i c xc hc hxc)])
          have hX_inc_Z : incSet (T.hiSet i c' []) Z :=
            incSet_of_witness (T.w (cycNext i)) (by simp [hiSet]) hwn zc' hZzc'
              (by simp [hiSet, hzc', T.g_elem_ne_w hgzc'])
          have hB_inc_P : incSet (T.lowSet i b 0) (T.pairSet i) :=
            ⟨T.low_not_le_pair hb, T.pair_not_le_low hb⟩
          have hB_inc_A : incSet (T.lowSet i b 0) (T.lowSet i c 0) :=
            incSet_of_witness zb (by simp [lowSet, hzb])
              (by simp [lowSet, T.part_false_of_ne hb hc hbc hzb, T.g_elem_ne_w hgzb])
              xc (by simp [lowSet, hxc])
              (by simp [lowSet, T.part_false_of_ne hc hb hbc.symm hxc, T.g_elem_ne_w (T.part_sub_g i c xc hc hxc)])
          have hP_inc_A : incSet (T.pairSet i) (T.lowSet i c 0) :=
            ⟨T.pair_not_le_low hc, T.low_not_le_pair hc⟩
          exact ⟨T.lowSet i b 0, T.pairSet i, T.lowSet i c 0, T.hiSet i c' [], Z,
            Or.inr ⟨i, Or.inl ⟨b, 0, hb, Nat.zero_le _, rfl⟩⟩,
            Or.inr ⟨i, Or.inr rfl⟩,
            Or.inr ⟨i, Or.inl ⟨c, 0, hc, Nat.zero_le _, rfl⟩⟩,
            Or.inr ⟨i, Or.inl ⟨c', [], hc', nil_mem_sublists _, rfl⟩⟩,
            Or.inl rfl,
            ⟨hB_lt_X, hP_lt_X, hA_lt_X, hA_lt_Y, hB_inc_Z, hP_inc_Z, hX_inc_Z, hB_inc_P, hB_inc_A, hP_inc_A⟩⟩
        · -- Only parts c and b meet Z; since Z is not contained in part i c, Z meets part i b!
          have hb_hit : ∃ yb, T.part i b yb = true ∧ Z yb = true := by
            apply Classical.byContradiction
            intro hno
            apply hInOne
            refine ⟨c, hc, fun x hgx hzx => ?_⟩
            rcases T.part_cover i x hgx with ⟨d, hd, hxd⟩
            by_cases h1 : d = c
            · subst h1; exact hxd
            · by_cases h2 : d = b
              · subst h2; exact absurd ⟨x, hxd, hzx⟩ hno
              · exact absurd ⟨d, x, hd, h1, h2, hxd, hzx⟩ hThird
          rcases hb_hit with ⟨yb, hyb, hZyb⟩
          have hgyb := T.part_sub_g i b yb hb hyb
          have hgzb := T.part_sub_g i b zb hb hzb
          rcases pick_one_other (T.numParts i) c b (T.numParts_ge3 i) with ⟨c', hc', hc'c, hc'b⟩
          rcases T.core_clean i c' hc' with ⟨xc', hxc', _, _⟩
          have hgc' := T.part_sub_g i c' xc' hc' hxc'
          have hC_lt_X : ltSet (T.lowSet i c' 0) (T.hiSet i b []) :=
            ltSet_of_le_witness (T.low_le_hi_of_ne hc' hb hc'b) (T.w (cycNext i)) (by simp [hiSet])
              (T.low_not_w_ne hc' (cycNext_ne i))
          have hP_lt_X : ltSet (T.pairSet i) (T.hiSet i b []) :=
            ltSet_of_le_witness T.pair_le_hi xc (T.hi_mem_other_part hc hb hbc.symm hxc)
              (by simp [pairSet, T.g_elem_ne_w (T.part_sub_g i c xc hc hxc)])
          have hA_lt_X : ltSet (T.lowSet i c 0) (T.hiSet i b []) :=
            ltSet_of_le_witness (T.low_le_hi_of_ne hc hb hbc.symm) (T.w (cycNext i)) (by simp [hiSet])
              (T.low_not_w_ne hc (cycNext_ne i))
          have hA_lt_Z : ltSet (T.lowSet i c 0) Z :=
            ltSet_of_le_witness (fun x hx => by
              rw [T.low0_mem_part] at hx; rcases hx with hp | rfl; exact hcsub x hp; exact hwi)
              yb hZyb (by simp [lowSet, T.part_false_of_ne hb hc hbc hyb, T.g_elem_ne_w hgyb])
          have hC_inc_Z : incSet (T.lowSet i c' 0) Z :=
            incSet_of_witness xc' (by simp [lowSet, hxc'])
              (by cases hh : Z xc'; rfl; exact absurd ⟨c', xc', hc', hc'c, hc'b, hxc', hh⟩ hThird)
              xc (hcsub xc hxc)
              (by simp [lowSet, T.part_false_of_ne hc hc' hc'c.symm hxc, T.g_elem_ne_w (T.part_sub_g i c xc hc hxc)])
          have hP_inc_Z : incSet (T.pairSet i) Z :=
            incSet_of_witness (T.w (cycNext i)) (by simp [pairSet]) hwn xc (hcsub xc hxc)
              (by simp [pairSet, T.g_elem_ne_w (T.part_sub_g i c xc hc hxc)])
          have hX_inc_Z : incSet (T.hiSet i b []) Z :=
            incSet_of_witness (T.w (cycNext i)) (by simp [hiSet]) hwn yb hZyb
              (by simp [hiSet, hyb, T.g_elem_ne_w hgyb])
          have hC_inc_P : incSet (T.lowSet i c' 0) (T.pairSet i) :=
            ⟨T.low_not_le_pair hc', T.pair_not_le_low hc'⟩
          have hC_inc_A : incSet (T.lowSet i c' 0) (T.lowSet i c 0) :=
            incSet_of_witness xc' (by simp [lowSet, hxc'])
              (by simp [lowSet, T.part_false_of_ne hc' hc hc'c hxc', T.g_elem_ne_w hgc'])
              xc (by simp [lowSet, hxc])
              (by simp [lowSet, T.part_false_of_ne hc hc' hc'c.symm hxc, T.g_elem_ne_w (T.part_sub_g i c xc hc hxc)])
          have hP_inc_A : incSet (T.pairSet i) (T.lowSet i c 0) :=
            ⟨T.pair_not_le_low hc, T.low_not_le_pair hc⟩
          exact ⟨T.lowSet i c' 0, T.pairSet i, T.lowSet i c 0, T.hiSet i b [], Z,
            Or.inr ⟨i, Or.inl ⟨c', 0, hc', Nat.zero_le _, rfl⟩⟩,
            Or.inr ⟨i, Or.inr rfl⟩,
            Or.inr ⟨i, Or.inl ⟨c, 0, hc, Nat.zero_le _, rfl⟩⟩,
            Or.inr ⟨i, Or.inl ⟨b, [], hb, nil_mem_sublists _, rfl⟩⟩,
            Or.inl rfl,
            ⟨hC_lt_X, hP_lt_X, hA_lt_X, hA_lt_Z, hC_inc_Z, hP_inc_Z, hX_inc_Z, hC_inc_P, hC_inc_A, hP_inc_A⟩⟩
      · -- Subcase 2d: Z is not contained in any part i c, and NO part i c is contained in Z!
        rcases hZg with ⟨z0, hgz0, hz0⟩
        rcases T.part_cover i z0 hgz0 with ⟨a0, ha0, hza0⟩
        rcases pick_two_other (T.numParts i) a0 (T.numParts_ge3 i) ha0 with ⟨b0, _, hb0, _, hba, _, _⟩
        have hnot_sub : ∀ c, c < T.numParts i → ∃ x, T.part i c x = true ∧ Z x = false := by
          intro c hc
          apply Classical.byContradiction
          intro hno
          exact hHasFull ⟨c, hc, fun x hx => by cases hh : Z x; exact absurd ⟨x, hx, hh⟩ hno; rfl⟩
        rcases hnot_sub a0 ha0 with ⟨ya, hya, hZya⟩
        rcases hnot_sub b0 hb0 with ⟨yb, hyb, hZyb⟩
        have hZ_other : ∃ z1, T.g z1 = true ∧ Z z1 = true ∧ T.part i a0 z1 = false := by
          apply Classical.byContradiction
          intro hno
          apply hInOne
          refine ⟨a0, ha0, fun x hgx hzx => ?_⟩
          cases hh : T.part i a0 x; exact absurd ⟨x, hgx, hzx, hh⟩ hno; rfl
        rcases hZ_other with ⟨z1, hgz1, hz1, hz1na⟩
        have hA_inc_Z : incSet (T.lowSet i a0 0) Z :=
          incSet_of_witness ya (by simp [lowSet, hya]) hZya z1 hz1
            (by simp [lowSet, hz1na, T.g_elem_ne_w hgz1])
        have hB_inc_Z : incSet (T.lowSet i b0 0) Z :=
          incSet_of_witness yb (by simp [lowSet, hyb]) hZyb z0 hz0
            (by simp [lowSet, T.part_false_of_ne ha0 hb0 hba.symm hza0, T.g_elem_ne_w hgz0])
        have hZ_inc_Y : incSet Z (T.hiSet i a0 []) :=
          incSet_of_witness z0 hz0 (by simp [hiSet, hza0, T.g_elem_ne_w hgz0])
            (T.w (cycNext i)) (by simp [hiSet]) hwn
        have hA_lt_X : ltSet (T.lowSet i a0 0) (T.topGSet i) :=
          ltSet_of_le_witness (T.low_le_topG ha0) z1 (by simp [topGSet, hgz1])
            (by simp [lowSet, hz1na, T.g_elem_ne_w hgz1])
        have hB_lt_X : ltSet (T.lowSet i b0 0) (T.topGSet i) :=
          ltSet_of_le_witness (T.low_le_topG hb0) z0 (by simp [topGSet, hgz0])
            (by simp [lowSet, T.part_false_of_ne ha0 hb0 hba.symm hza0, T.g_elem_ne_w hgz0])
        have hB_lt_Y : ltSet (T.lowSet i b0 0) (T.hiSet i a0 []) :=
          ltSet_of_le_witness (T.low_le_hi_of_ne hb0 ha0 hba) (T.w (cycNext i)) (by simp [hiSet])
            (T.low_not_w_ne hb0 (cycNext_ne i))
        have hA_inc_Y : incSet (T.lowSet i a0 0) (T.hiSet i a0 []) :=
          ⟨T.low_not_le_hi_same ha0 (nil_mem_sublists _), T.hi_not_le_low ha0⟩
        have hX_inc_Y : incSet (T.topGSet i) (T.hiSet i a0 []) :=
          ⟨T.topG_not_le_hi ha0 (nil_mem_sublists _), T.hi_not_le_topG⟩
        have hA_inc_B : incSet (T.lowSet i a0 0) (T.lowSet i b0 0) :=
          incSet_of_witness ya (by simp [lowSet, hya])
            (by simp [lowSet, T.part_false_of_ne ha0 hb0 hba.symm hya, T.g_elem_ne_w (T.part_sub_g i a0 ya ha0 hya)])
            yb (by simp [lowSet, hyb])
            (by simp [lowSet, T.part_false_of_ne hb0 ha0 hba hyb, T.g_elem_ne_w (T.part_sub_g i b0 yb hb0 hyb)])
        exact ⟨T.lowSet i a0 0, Z, T.lowSet i b0 0, T.topGSet i, T.hiSet i a0 [],
          Or.inr ⟨i, Or.inl ⟨a0, 0, ha0, Nat.zero_le _, rfl⟩⟩,
          Or.inl rfl,
          Or.inr ⟨i, Or.inl ⟨b0, 0, hb0, Nat.zero_le _, rfl⟩⟩,
          Or.inr ⟨i, Or.inr rfl⟩,
          Or.inr ⟨i, Or.inl ⟨a0, [], ha0, nil_mem_sublists _, rfl⟩⟩,
          ⟨hA_lt_X, hZ_lt_topG, hB_lt_X, hB_lt_Y, hA_inc_Y, hZ_inc_Y, hX_inc_Y, hA_inc_Z, hA_inc_B, incSet_symm hB_inc_Z⟩⟩
  · -- Subcase 2a: Z = {w i} (no g-element).
    let j := cycPrev i
    have hnj : cycNext j = i := cycNext_prev i
    have hnp : j ≠ i := cycPrev_ne i
    have h3 : 3 ≤ T.numParts j := T.numParts_ge3 j
    rcases T.core_clean j 0 (by omega) with ⟨x0, hx0, _, _⟩
    rcases T.core_clean j 1 (by omega) with ⟨x1, hx1, _, _⟩
    rcases T.core_clean j 2 (by omega) with ⟨x2, hx2, _, _⟩
    have hZ_no_g : ∀ x, T.g x = true → Z x = false := fun x hgx => by
      cases hz : Z x; rfl; exact absurd ⟨x, hgx, hz⟩ hZg
    have hZ_lt_X : ltSet Z (T.hiSet j 0 []) :=
      ltSet_of_le_witness (fun x hx => by
        rw [T.hi_nil_eq]; rcases hZ_g_or_wi x hx with hg | rfl
        · rw [hZ_no_g x hg] at hx; cases hx
        · right; right; rw [hnj])
        (T.w j) (by simp [hiSet]) hwp
    have hZ_lt_Y : ltSet Z (T.topGSet i) :=
      ltSet_of_le_witness hZ_le_topG x0 (by simp [topGSet, T.part_sub_g j 0 x0 (by omega) hx0])
        (hZ_no_g x0 (T.part_sub_g j 0 x0 (by omega) hx0))
    have hD1_lt_X : ltSet (T.lowSet j 1 0) (T.hiSet j 0 []) :=
      ltSet_of_le_witness (T.low_le_hi_of_ne (by omega) (by omega) (by omega))
        (T.w i) (by simp [hiSet, hnj]) (by rw [← hnj]; exact T.low_not_w_ne (by omega) (cycNext_ne j))
    have hD2_lt_X : ltSet (T.lowSet j 2 0) (T.hiSet j 0 []) :=
      ltSet_of_le_witness (T.low_le_hi_of_ne (by omega) (by omega) (by omega))
        (T.w i) (by simp [hiSet, hnj]) (by rw [← hnj]; exact T.low_not_w_ne (by omega) (cycNext_ne j))
    have hD1_inc_Z : incSet (T.lowSet j 1 0) Z :=
      incSet_of_witness (T.w j) (T.low0_has_w j 1) hwp (T.w i) hwi
        (by rw [← hnj]; exact T.low_not_w_ne (by omega) (cycNext_ne j))
    have hD2_inc_Z : incSet (T.lowSet j 2 0) Z :=
      incSet_of_witness (T.w j) (T.low0_has_w j 2) hwp (T.w i) hwi
        (by rw [← hnj]; exact T.low_not_w_ne (by omega) (cycNext_ne j))
    have hD1_inc_D2 : incSet (T.lowSet j 1 0) (T.lowSet j 2 0) :=
      incSet_of_witness x1 (by simp [lowSet, hx1])
        (by simp [lowSet, T.part_false_of_ne (c1 := 1) (c2 := 2) (by omega) (by omega) (by decide) hx1, T.g_elem_ne_w (T.part_sub_g j 1 x1 (by omega) hx1)])
        x2 (by simp [lowSet, hx2])
        (by simp [lowSet, T.part_false_of_ne (c1 := 2) (c2 := 1) (by omega) (by omega) (by decide) hx2, T.g_elem_ne_w (T.part_sub_g j 2 x2 (by omega) hx2)])
    exact ⟨T.lowSet j 1 0, T.lowSet j 2 0, Z, T.hiSet j 0 [], T.topGSet i,
      Or.inr ⟨j, Or.inl ⟨1, 0, by omega, Nat.zero_le _, rfl⟩⟩,
      Or.inr ⟨j, Or.inl ⟨2, 0, by omega, Nat.zero_le _, rfl⟩⟩,
      Or.inl rfl,
      Or.inr ⟨j, Or.inl ⟨0, [], by omega, nil_mem_sublists _, rfl⟩⟩,
      Or.inr ⟨i, Or.inr rfl⟩,
      ⟨hD1_lt_X, hD2_lt_X, hZ_lt_X, hZ_lt_Y,
       T.cross_inc hnp (MemFi.low 1 0 (by omega) (Nat.zero_le _)) MemFi.topG,
       T.cross_inc hnp (MemFi.low 2 0 (by omega) (Nat.zero_le _)) MemFi.topG,
       T.cross_inc hnp (MemFi.hi 0 [] (by omega) (nil_mem_sublists _)) MemFi.topG,
       hD1_inc_D2, hD1_inc_Z, hD2_inc_Z⟩⟩

/-- Case 3: Z contains at least two elements of W, including `{w i, w (cycNext i)}`. -/
theorem sat_case3 {i : Fin 3} {Z : Fin n → Bool} (hnot : ¬ ∃ B ∈ T.family, SetEq Z B)
    (hwi : Z (T.w i) = true) (hwn : Z (T.w (cycNext i)) = true) :
    T.PolarSat Z := by
  let j := cycNext i
  let l := cycPrev i
  have hP_le_Z : leSet (T.pairSet i) Z := fun x hx => by
    simp only [pairSet, Bool.or_eq_true, decide_eq_true_eq] at hx
    rcases hx with rfl | rfl; exact hwi; exact hwn
  have hZ_ne_pair : ¬ SetEq Z (T.pairSet i) :=
    T.Z_not_eq_mem hnot (T.mem_family_iff.mpr (by
      cases i with | mk v hv => match v with
      | 0 => exact Or.inr (Or.inr (Or.inl MemFi.pair))
      | 1 => exact Or.inr (Or.inr (Or.inr (Or.inl MemFi.pair)))
      | 2 => exact Or.inr (Or.inr (Or.inr (Or.inr MemFi.pair)))))
  have hZ_ne_full : ¬ SetEq Z (fullSet n) :=
    T.Z_not_eq_mem hnot T.full_mem_family
  -- Subcase 3a: at least two distinct parts of `i` are NOT contained in Z.
  by_cases hTwoMiss : ∃ c1 c2, c1 < T.numParts i ∧ c2 < T.numParts i ∧ c1 ≠ c2 ∧
      (∃ x1, T.part i c1 x1 = true ∧ Z x1 = false) ∧
      (∃ x2, T.part i c2 x2 = true ∧ Z x2 = false)
  · rcases hTwoMiss with ⟨c1, c2, hc1, hc2, h12, ⟨x1, hx1, hZx1⟩, ⟨x2, hx2, hZx2⟩⟩
    have hP_lt_Z : ltSet (T.pairSet i) Z :=
      ltSet_of_le_witness hP_le_Z |> fun f => by
        by_cases h3 : Z (T.w l) = true
        · exact f (T.w l) h3 (by simp [pairSet]; exact ⟨T.w_ne (cycPrev_ne i), T.w_ne (cycPrev_ne_next i)⟩)
        · have hnot_g : ∃ z, T.g z = true ∧ Z z = true := by
            apply Classical.byContradiction
            intro hno; apply hZ_ne_pair; intro x
            cases hz : Z x
            · cases hp : T.pairSet i x
              · rfl
              · have := hP_le_Z x hp; rw [hz] at this; cases this
            · rcases T.g_cover x with hg | h0 | h1 | h2
              · exact absurd ⟨x, hg, hz⟩ hno
              · rcases fin3_cases i 0 with h | h | h
                · simp [pairSet, h0, h]
                · simp [pairSet, h0, h]
                · exfalso; apply h3; rw [show l = 0 by exact h.symm]; rw [← h0]; exact hz
              · rcases fin3_cases i 1 with h | h | h
                · simp [pairSet, h1, h]
                · simp [pairSet, h1, h]
                · exfalso; apply h3; rw [show l = 1 by exact h.symm]; rw [← h1]; exact hz
              · rcases fin3_cases i 2 with h | h | h
                · simp [pairSet, h2, h]
                · simp [pairSet, h2, h]
                · exfalso; apply h3; rw [show l = 2 by exact h.symm]; rw [← h2]; exact hz
          rcases hnot_g with ⟨z, hgz, hz⟩
          exact f z hz (by simp [pairSet, T.g_elem_ne_w hgz])
    have hlow_lt_hi : ∀ c c', c < T.numParts i → c' < T.numParts i → c ≠ c' →
        ltSet (T.lowSet i c 0) (T.hiSet i c' []) := fun c c' hc hc' hne =>
      ltSet_of_le_witness (T.low_le_hi_of_ne hc hc' hne) (T.w j) (by simp [j, hiSet])
        (T.low_not_w_ne hc (cycNext_ne i))
    have hbuild : ∀ c1' c2' c3' y1 y2 z3,
        c1' < T.numParts i → c2' < T.numParts i → c3' < T.numParts i →
        c1' ≠ c2' → c1' ≠ c3' → c2' ≠ c3' →
        T.part i c1' y1 = true → Z y1 = false →
        T.part i c2' y2 = true → Z y2 = false →
        T.part i c3' z3 = true → Z z3 = true →
        T.PolarSat Z := by
      intro c1' c2' c3' y1 y2 z3 h1 h2 h3 hn12 hn13 hn23 hy1 hZy1 hy2 hZy2 hz3 hZz3
      have hgy1 := T.part_sub_g i c1' y1 h1 hy1
      have hgy2 := T.part_sub_g i c2' y2 h2 hy2
      have hgz3 := T.part_sub_g i c3' z3 h3 hz3
      have hX_inc_Z : incSet (T.hiSet i c3' []) Z :=
        incSet_of_witness y1 (T.hi_mem_other_part h1 h3 hn13 hy1) hZy1 z3 hZz3
          (by simp [hiSet, hz3, T.g_elem_ne_w hgz3])
      have h1_inc_Z : incSet (T.lowSet i c1' 0) Z :=
        incSet_of_witness y1 (by simp [lowSet, hy1]) hZy1 (T.w j) hwn (T.low_not_w_ne h1 (cycNext_ne i))
      have h2_inc_Z : incSet (T.lowSet i c2' 0) Z :=
        incSet_of_witness y2 (by simp [lowSet, hy2]) hZy2 (T.w j) hwn (T.low_not_w_ne h2 (cycNext_ne i))
      have h1_inc_2 : incSet (T.lowSet i c1' 0) (T.lowSet i c2' 0) :=
        incSet_of_witness y1 (by simp [lowSet, hy1])
          (by simp [lowSet, T.part_false_of_ne h1 h2 hn12 hy1, T.g_elem_ne_w hgy1])
          y2 (by simp [lowSet, hy2])
          (by simp [lowSet, T.part_false_of_ne h2 h1 hn12.symm hy2, T.g_elem_ne_w hgy2])
      exact ⟨T.lowSet i c1' 0, T.lowSet i c2' 0, T.pairSet i, T.hiSet i c3' [], Z,
        Or.inr ⟨i, Or.inl ⟨c1', 0, h1, Nat.zero_le _, rfl⟩⟩,
        Or.inr ⟨i, Or.inl ⟨c2', 0, h2, Nat.zero_le _, rfl⟩⟩,
        Or.inr ⟨i, Or.inr rfl⟩,
        Or.inr ⟨i, Or.inl ⟨c3', [], h3, nil_mem_sublists _, rfl⟩⟩,
        Or.inl rfl,
        ⟨hlow_lt_hi c1' c3' h1 h3 hn13, hlow_lt_hi c2' c3' h2 h3 hn23,
         ltSet_of_le_witness T.pair_le_hi y1 (T.hi_mem_other_part h1 h3 hn13 hy1) (by simp [pairSet, T.g_elem_ne_w hgy1]),
         hP_lt_Z, h1_inc_Z, h2_inc_Z, hX_inc_Z, h1_inc_2,
         ⟨T.low_not_le_pair h1, T.pair_not_le_low h1⟩,
         ⟨T.low_not_le_pair h2, T.pair_not_le_low h2⟩⟩⟩
    by_cases hThirdHit : ∃ c3 z3, c3 < T.numParts i ∧ c3 ≠ c1 ∧ c3 ≠ c2 ∧ T.part i c3 z3 = true ∧ Z z3 = true
    · rcases hThirdHit with ⟨c3, z3, hc3, h31, h32, hz3, hZz3⟩
      exact hbuild c1 c2 c3 x1 x2 z3 hc1 hc2 hc3 h12 h31.symm h32.symm hx1 hZx1 hx2 hZx2 hz3 hZz3
    · rcases pick_one_other (T.numParts i) c1 c2 (T.numParts_ge3 i) with ⟨c3, hc3, h31, h32⟩
      rcases T.core_clean i c3 hc3 with ⟨x3, hx3, _, _⟩
      by_cases h1Hit : ∃ z1, T.part i c1 z1 = true ∧ Z z1 = true
      · rcases h1Hit with ⟨z1, hz1, hZz1⟩
        have hZx3 : Z x3 = false := by cases hh : Z x3; rfl; exact absurd ⟨c3, x3, hc3, h31, h32, hx3, hh⟩ hThirdHit
        exact hbuild c2 c3 c1 x2 x3 z1 hc2 hc3 hc1 h32.symm h12.symm h31 hx2 hZx2 hx3 hZx3 hz1 hZz1
      · by_cases h2Hit : ∃ z2, T.part i c2 z2 = true ∧ Z z2 = true
        · rcases h2Hit with ⟨z2, hz2, hZz2⟩
          have hZx3 : Z x3 = false := by cases hh : Z x3; rfl; exact absurd ⟨c3, x3, hc3, h31, h32, hx3, hh⟩ hThirdHit
          exact hbuild c1 c3 c2 x1 x3 z2 hc1 hc3 hc2 h31.symm h12 h32 hx1 hZx1 hx3 hZx3 hz2 hZz2
        · -- Z misses ALL of g! Since Z ≠ pairSet i, Z = W = {w0, w1, w2}!
          have hZwl : Z (T.w l) = true := by
            apply Classical.byContradiction
            intro hno; apply hZ_ne_pair; intro x
            cases hz : Z x
            · cases hp : T.pairSet i x
              · rfl
              · have := hP_le_Z x hp; rw [hz] at this; cases this
            · rcases T.g_cover x with hg | h0 | h1 | h2
              · rcases T.part_cover i x hg with ⟨c, hc, hxc⟩
                by_cases h_1 : c = c1
                · subst h_1; exact absurd ⟨x, hxc, hz⟩ h1Hit
                · by_cases h_2 : c = c2
                  · subst h_2; exact absurd ⟨x, hxc, hz⟩ h2Hit
                  · exact absurd ⟨c, x, hc, h_1, h_2, hxc, hz⟩ hThirdHit
              · rcases fin3_cases i 0 with h | h | h
                · simp [pairSet, h0, h]
                · simp [pairSet, h0, h]
                · exfalso; apply hno; rw [show l = 0 by exact h.symm]; rw [← h0]; exact hz
              · rcases fin3_cases i 1 with h | h | h
                · simp [pairSet, h1, h]
                · simp [pairSet, h1, h]
                · exfalso; apply hno; rw [show l = 1 by exact h.symm]; rw [← h1]; exact hz
              · rcases fin3_cases i 2 with h | h | h
                · simp [pairSet, h2, h]
                · simp [pairSet, h2, h]
                · exfalso; apply hno; rw [show l = 2 by exact h.symm]; rw [← h2]; exact hz
          have hZx3 : Z x3 = false := by cases hh : Z x3; rfl; exact absurd ⟨c3, x3, hc3, h31, h32, hx3, hh⟩ hThirdHit
          have hX_inc_Z : incSet (T.hiSet i c3 []) Z :=
            incSet_of_witness x1 (T.hi_mem_other_part hc1 hc3 h31.symm hx1) hZx1 (T.w l) hZwl (T.hi_not_w_prev hc3 (nil_mem_sublists _))
          have h1_inc_Z : incSet (T.lowSet i c1 0) Z :=
            incSet_of_witness x1 (by simp [lowSet, hx1]) hZx1 (T.w j) hwn (T.low_not_w_ne hc1 (cycNext_ne i))
          have h2_inc_Z : incSet (T.lowSet i c2 0) Z :=
            incSet_of_witness x2 (by simp [lowSet, hx2]) hZx2 (T.w j) hwn (T.low_not_w_ne hc2 (cycNext_ne i))
          have h1_inc_2 : incSet (T.lowSet i c1 0) (T.lowSet i c2 0) :=
            incSet_of_witness x1 (by simp [lowSet, hx1])
              (by simp [lowSet, T.part_false_of_ne hc1 hc2 h12 hx1, T.g_elem_ne_w (T.part_sub_g i c1 x1 hc1 hx1)])
              x2 (by simp [lowSet, hx2])
              (by simp [lowSet, T.part_false_of_ne hc2 hc1 h12.symm hx2, T.g_elem_ne_w (T.part_sub_g i c2 x2 hc2 hx2)])
          exact ⟨T.lowSet i c1 0, T.lowSet i c2 0, T.pairSet i, T.hiSet i c3 [], Z,
            Or.inr ⟨i, Or.inl ⟨c1, 0, hc1, Nat.zero_le _, rfl⟩⟩,
            Or.inr ⟨i, Or.inl ⟨c2, 0, hc2, Nat.zero_le _, rfl⟩⟩,
            Or.inr ⟨i, Or.inr rfl⟩,
            Or.inr ⟨i, Or.inl ⟨c3, [], hc3, nil_mem_sublists _, rfl⟩⟩,
            Or.inl rfl,
            ⟨hlow_lt_hi c1 c3 hc1 hc3 h31.symm, hlow_lt_hi c2 c3 hc2 hc3 h32.symm,
             ltSet_of_le_witness T.pair_le_hi x1 (T.hi_mem_other_part hc1 hc3 h31.symm hx1)
               (by simp [pairSet, T.g_elem_ne_w (T.part_sub_g i c1 x1 hc1 hx1)]),
             hP_lt_Z, h1_inc_Z, h2_inc_Z, hX_inc_Z, h1_inc_2,
             ⟨T.low_not_le_pair hc1, T.pair_not_le_low hc1⟩,
             ⟨T.low_not_le_pair hc2, T.pair_not_le_low hc2⟩⟩⟩
  · -- At most one part of `i` is not contained in Z.
    by_cases hAllIn : ∀ c, c < T.numParts i → ∀ x, T.part i c x = true → Z x = true
    · -- Subcase 3b: all of g is in Z! Since Z ≠ fullSet n, Z(w l) = false!
      have hZ_g : ∀ x, T.g x = true → Z x = true := fun x hg => by
        rcases T.part_cover i x hg with ⟨c, hc, hxc⟩; exact hAllIn c hc x hxc
      have hZwl : Z (T.w l) = false := by
        cases h : Z (T.w l)
        · rfl
        · exfalso; apply hZ_ne_full; intro x
          rcases T.g_cover x with hg | h0 | h1 | h2
          · simp [fullSet, hZ_g x hg]
          · rcases fin3_cases i 0 with h' | h' | h' <;> subst h0
            · rw [h']; simp [fullSet, hwi]
            · rw [h']; simp [fullSet, hwn]
            · rw [h']; simp [fullSet]; exact h
          · rcases fin3_cases i 1 with h' | h' | h' <;> subst h1
            · rw [h']; simp [fullSet, hwi]
            · rw [h']; simp [fullSet, hwn]
            · rw [h']; simp [fullSet]; exact h
          · rcases fin3_cases i 2 with h' | h' | h' <;> subst h2
            · rw [h']; simp [fullSet, hwi]
            · rw [h']; simp [fullSet, hwn]
            · rw [h']; simp [fullSet]; exact h
      have hi3 := T.numParts_ge3 i
      have hj3 := T.numParts_ge3 j
      rcases T.core_clean i 0 (by omega) with ⟨xa, hxa, _, _⟩
      rcases T.core_clean i 1 (by omega) with ⟨xb, hxb, _, _⟩
      rcases T.core_clean j 0 (by omega) with ⟨xc, hxc, _, _⟩
      rcases T.core_clean j 1 (by omega) with ⟨xd, hxd, _, _⟩
      have hlow_lt_Z : ∀ (p : Fin 3) c, c < T.numParts p → (p = i ∨ p = j) → ltSet (T.lowSet p c 0) Z := by
        intro p c hc hp
        exact ltSet_of_le_witness (fun x hx => by
          rw [T.low0_mem_part] at hx
          rcases hx with hx' | rfl
          · exact hZ_g x (T.part_sub_g p c x hc hx')
          · rcases hp with rfl | rfl; exact hwi; exact hwn)
          (if p = i then T.w j else T.w i)
          (by split <;> assumption)
          (by split
              · rename_i heq; subst heq; exact T.low_not_w_ne hc (cycNext_ne p)
              · rename_i hne; have : p = j := hp.resolve_left hne; subst this
                exact T.low_not_w_ne hc (cycNext_ne i).symm)
      have hA_inc_B : incSet (T.lowSet i 0 0) (T.lowSet i 1 0) :=
        incSet_of_witness xa (by simp [lowSet, hxa])
          (by simp [lowSet, T.part_false_of_ne (c1 := 0) (c2 := 1) (by omega) (by omega) (by decide) hxa, T.g_elem_ne_w (T.part_sub_g i 0 xa (by omega) hxa)])
          xb (by simp [lowSet, hxb])
          (by simp [lowSet, T.part_false_of_ne (c1 := 1) (c2 := 0) (by omega) (by omega) (by decide) hxb, T.g_elem_ne_w (T.part_sub_g i 1 xb (by omega) hxb)])
      have hZ_inc_Y : incSet Z (T.hiSet j 1 []) :=
        incSet_of_witness (T.w i) hwi (by
          have : i = cycPrev j := (cycPrev_next i).symm
          rw [this]; exact T.hi_not_w_prev (by omega) (nil_mem_sublists _))
          (T.w l) (by simp [hiSet, show l = cycNext j from (cycNext_next i).symm]) hZwl
      have hC_lt_Y : ltSet (T.lowSet j 0 0) (T.hiSet j 1 []) :=
        ltSet_of_le_witness (T.low_le_hi_of_ne (c1 := 0) (c2 := 1) (by omega) (by omega) (by decide))
          (T.w l) (by simp [hiSet, show l = cycNext j from (cycNext_next i).symm])
          (by rw [show l = cycNext j from (cycNext_next i).symm]; exact T.low_not_w_ne (by omega) (cycNext_ne j))
      have hi0 : 0 < T.numParts i := by omega
      have hi1 : 1 < T.numParts i := by omega
      have hj0 : 0 < T.numParts j := by omega
      have hj1 : 1 < T.numParts j := by omega
      exact ⟨T.lowSet i 0 0, T.lowSet i 1 0, T.lowSet j 0 0, Z, T.hiSet j 1 [],
        Or.inr ⟨i, Or.inl ⟨0, 0, hi0, Nat.zero_le _, rfl⟩⟩,
        Or.inr ⟨i, Or.inl ⟨1, 0, hi1, Nat.zero_le _, rfl⟩⟩,
        Or.inr ⟨j, Or.inl ⟨0, 0, hj0, Nat.zero_le _, rfl⟩⟩,
        Or.inl rfl,
        Or.inr ⟨j, Or.inl ⟨1, [], hj1, nil_mem_sublists _, rfl⟩⟩,
        ⟨hlow_lt_Z i 0 hi0 (Or.inl rfl),
         hlow_lt_Z i 1 hi1 (Or.inl rfl),
         hlow_lt_Z j 0 hj0 (Or.inr rfl),
         hC_lt_Y,
         T.cross_inc (cycNext_ne i).symm (MemFi.low 0 0 hi0 (Nat.zero_le _)) (MemFi.hi 1 [] hj1 (nil_mem_sublists _)),
         T.cross_inc (cycNext_ne i).symm (MemFi.low 1 0 hi1 (Nat.zero_le _)) (MemFi.hi 1 [] hj1 (nil_mem_sublists _)),
         hZ_inc_Y, hA_inc_B,
         T.cross_inc (cycNext_ne i).symm (MemFi.low 0 0 hi0 (Nat.zero_le _)) (MemFi.low 0 0 hj0 (Nat.zero_le _)),
         T.cross_inc (cycNext_ne i).symm (MemFi.low 1 0 hi1 (Nat.zero_le _)) (MemFi.low 0 0 hj0 (Nat.zero_le _))⟩⟩
    · -- Subcase 3c: EXACTLY one part c0 of `i` has missing elements in Z!
      have hex_c0 : ∃ c0 x0, c0 < T.numParts i ∧ T.part i c0 x0 = true ∧ Z x0 = false := by
        apply Classical.byContradiction
        intro hno; apply hAllIn; intro c hc x hx
        cases hz : Z x; exact absurd ⟨c, x, hc, hx, hz⟩ hno; rfl
      rcases hex_c0 with ⟨c0, x0, hc0, hx0, hZx0⟩
      have hOther_in_Z : ∀ c, c < T.numParts i → c ≠ c0 → ∀ x, T.part i c x = true → Z x = true := by
        intro c hc hne x hx
        cases hz : Z x; exact absurd ⟨c, c0, hc, hc0, hne, ⟨x, hx, hz⟩, ⟨x0, hx0, hZx0⟩⟩ hTwoMiss; rfl
      have hOutside_in_Z : ∀ x, T.g x = true → T.part i c0 x = false → Z x = true := by
        intro x hgx hnp
        rcases T.part_cover i x hgx with ⟨c, hc, hxc⟩
        have hne : c ≠ c0 := fun heq => by subst heq; rw [hnp] at hxc; cases hxc
        exact hOther_in_Z c hc hne x hxc
      by_cases hZwl : Z (T.w l) = true
      · -- Z contains all three of W!
        rcases pick_two_other (T.numParts i) c0 (T.numParts_ge3 i) hc0 with ⟨b, _, hb, _, hbc, _, _⟩
        rcases T.core_clean i b hb with ⟨xb, hxb, _, _⟩
        have hgx0 := T.part_sub_g i c0 x0 hc0 hx0
        have hB_lt_Z : ltSet (T.lowSet i b 0) Z :=
          ltSet_of_le_witness (fun x hx => by
            rw [T.low0_mem_part] at hx; rcases hx with hp | rfl; exact hOther_in_Z b hb hbc x hp; exact hwi)
            (T.w j) hwn (T.low_not_w_ne hb (cycNext_ne i))
        have hP1_lt_Z : ltSet (T.pairSet j) Z :=
          ltSet_of_le_witness (fun x hx => by
            simp only [pairSet, Bool.or_eq_true, decide_eq_true_eq] at hx
            rcases hx with rfl | rfl; exact hwn; rw [show cycNext j = l from cycNext_next i]; exact hZwl)
            (T.w i) hwi (by
              simp [pairSet]; exact ⟨T.w_ne (cycNext_ne i).symm, by
                rw [show cycNext j = l from cycNext_next i]; exact T.w_ne (cycPrev_ne i).symm⟩)
        have hP0_lt_Z : ltSet (T.pairSet i) Z :=
          ltSet_of_le_witness hP_le_Z (T.w l) hZwl
            (by simp [pairSet]; exact ⟨T.w_ne (cycPrev_ne i), T.w_ne (cycPrev_ne_next i)⟩)
        have hB_lt_Y : ltSet (T.lowSet i b 0) (T.topGSet i) :=
          ltSet_of_le_witness (T.low_le_topG hb) x0 (by simp [topGSet, hgx0])
            (by simp [lowSet, T.part_false_of_ne hc0 hb hbc.symm hx0, T.g_elem_ne_w hgx0])
        have hZ_inc_Y : incSet Z (T.topGSet i) :=
          incSet_of_witness (T.w j) hwn (by simp [topGSet, T.g_disj_w]; exact T.w_ne (cycNext_ne i))
            x0 (by simp [topGSet, hgx0]) hZx0
        have hP1_inc_Y : incSet (T.pairSet j) (T.topGSet i) :=
          incSet_of_witness (T.w j) (by simp [pairSet]) (by simp [topGSet, T.g_disj_w]; exact T.w_ne (cycNext_ne i))
            xb (by simp [topGSet, T.part_sub_g i b xb hb hxb])
            (by simp [pairSet, T.g_elem_ne_w (T.part_sub_g i b xb hb hxb)])
        have hP0_inc_Y : incSet (T.pairSet i) (T.topGSet i) :=
          incSet_of_witness (T.w j) (by simp [j, pairSet]) (by simp [topGSet, T.g_disj_w]; exact T.w_ne (cycNext_ne i))
            xb (by simp [topGSet, T.part_sub_g i b xb hb hxb])
            (by simp [pairSet, T.g_elem_ne_w (T.part_sub_g i b xb hb hxb)])
        have hP1_inc_P0 : incSet (T.pairSet j) (T.pairSet i) :=
          T.cross_inc (cycNext_ne i) MemFi.pair MemFi.pair
        have hP1_inc_B : incSet (T.pairSet j) (T.lowSet i b 0) :=
          T.cross_inc (cycNext_ne i) MemFi.pair (MemFi.low b 0 hb (Nat.zero_le _))
        have hP0_inc_B : incSet (T.pairSet i) (T.lowSet i b 0) :=
          ⟨T.pair_not_le_low hb, T.low_not_le_pair hb⟩
        exact ⟨T.pairSet j, T.pairSet i, T.lowSet i b 0, Z, T.topGSet i,
          Or.inr ⟨j, Or.inr rfl⟩,
          Or.inr ⟨i, Or.inr rfl⟩,
          Or.inr ⟨i, Or.inl ⟨b, 0, hb, Nat.zero_le _, rfl⟩⟩,
          Or.inl rfl,
          Or.inr ⟨i, Or.inr rfl⟩,
          ⟨hP1_lt_Z, hP0_lt_Z, hB_lt_Z, hB_lt_Y, hP1_inc_Y, hP0_inc_Y, hZ_inc_Y,
           hP1_inc_P0, hP1_inc_B, hP0_inc_B⟩⟩
      · -- Z ∩ W = {w i, w j}, so Z = (g \ part i c0) ∪ B ∪ {w i, w j} with B = Z ∩ part i c0!
        have hZwl_f : Z (T.w l) = false := by cases h : Z (T.w l); rfl; exact absurd h hZwl
        let B : Fin n → Bool := fun x => T.part i c0 x && Z x
        -- Case A: some part d of j = cycNext i has part i c0 ∩ part j d disjoint from Z!
        by_cases hMissCell : ∃ d, d < T.numParts j ∧
            ∀ x, T.part i c0 x = true → T.part j d x = true → Z x = true
        · rcases hMissCell with ⟨d1, hd1, hd1_full⟩
          rcases T.part_cover j x0 (T.part_sub_g i c0 x0 hc0 hx0) with ⟨d2, hd2, hx0d2⟩
          have hd2_ne : d2 ≠ d1 := fun heq => by subst heq; have := hd1_full x0 hx0 hx0d2; rw [hZx0] at this; cases this
          rcases pick_one_other (T.numParts j) d1 d2 (T.numParts_ge3 j) with ⟨d3, hd3, hd31, hd32⟩
          have hc0' : c0 < T.numParts (cycPrev j) := by rw [cycPrev_next]; exact hc0
          rcases T.core_hit j d1 c0 hd1 hc0' with ⟨xd1, hxd1, _, hxd1c, _⟩
          have hZxd1 : Z xd1 = true := hd1_full xd1 (by rw [cycPrev_next] at hxd1c; exact hxd1c) hxd1
          have hgxd1 := T.part_sub_g j d1 xd1 hd1 hxd1
          have hgx0 := T.part_sub_g i c0 x0 hc0 hx0
          have hD1_lt_Z : ltSet (T.lowSet j d1 0) Z :=
            ltSet_of_le_witness (fun x hx => by
              rw [T.low0_mem_part] at hx
              rcases hx with hxp | rfl
              · by_cases hpc : T.part i c0 x = true
                · exact hd1_full x hpc hxp
                · exact hOutside_in_Z x (T.part_sub_g j d1 x hd1 hxp) (by cases hh : T.part i c0 x; rfl; exact absurd hh hpc)
              · exact hwn)
              (T.w i) hwi (T.low_not_w_ne hd1 (cycNext_ne i).symm)
          have hD1_lt_X : ltSet (T.lowSet j d1 0) (T.hiSet j d3 []) :=
            ltSet_of_le_witness (T.low_le_hi_of_ne hd1 hd3 hd31.symm) (T.w l)
              (by simp [hiSet, show l = cycNext j from (cycNext_next i).symm])
              (by rw [show l = cycNext j from (cycNext_next i).symm]; exact T.low_not_w_ne hd1 (cycNext_ne j))
          have hD2_lt_X : ltSet (T.lowSet j d2 0) (T.hiSet j d3 []) :=
            ltSet_of_le_witness (T.low_le_hi_of_ne hd2 hd3 hd32.symm) (T.w l)
              (by simp [hiSet, show l = cycNext j from (cycNext_next i).symm])
              (by rw [show l = cycNext j from (cycNext_next i).symm]; exact T.low_not_w_ne hd2 (cycNext_ne j))
          have hP1_lt_X : ltSet (T.pairSet j) (T.hiSet j d3 []) :=
            ltSet_of_le_witness T.pair_le_hi xd1 (T.hi_mem_other_part hd1 hd3 hd31.symm hxd1)
              (by simp [pairSet, T.g_elem_ne_w hgxd1])
          have hD2_inc_Z : incSet (T.lowSet j d2 0) Z :=
            incSet_of_witness x0 (by simp [lowSet, hx0d2]) hZx0 (T.w i) hwi (T.low_not_w_ne hd2 (cycNext_ne i).symm)
          have hP1_inc_Z : incSet (T.pairSet j) Z :=
            incSet_of_witness (T.w l) (by simp [pairSet, show l = cycNext j from (cycNext_next i).symm]) hZwl_f
              (T.w i) hwi (by
                simp [pairSet]; exact ⟨T.w_ne (cycNext_ne i).symm, by
                  rw [show cycNext j = l from cycNext_next i]; exact T.w_ne (cycPrev_ne i).symm⟩)
          have hX_inc_Z : incSet (T.hiSet j d3 []) Z :=
            incSet_of_witness (T.w l) (by simp [hiSet, show l = cycNext j from (cycNext_next i).symm]) hZwl_f
              (T.w i) hwi (by
                rw [show i = cycPrev j from (cycPrev_next i).symm]; exact T.hi_not_w_prev hd3 (nil_mem_sublists _))
          have hD2_inc_D1 : incSet (T.lowSet j d2 0) (T.lowSet j d1 0) :=
            incSet_of_witness x0 (by simp [lowSet, hx0d2])
              (by simp [lowSet, T.part_false_of_ne hd2 hd1 hd2_ne hx0d2, T.g_elem_ne_w hgx0])
              xd1 (by simp [lowSet, hxd1])
              (by simp [lowSet, T.part_false_of_ne hd1 hd2 hd2_ne.symm hxd1, T.g_elem_ne_w hgxd1])
          exact ⟨T.lowSet j d2 0, T.pairSet j, T.lowSet j d1 0, T.hiSet j d3 [], Z,
            Or.inr ⟨j, Or.inl ⟨d2, 0, hd2, Nat.zero_le _, rfl⟩⟩,
            Or.inr ⟨j, Or.inr rfl⟩,
            Or.inr ⟨j, Or.inl ⟨d1, 0, hd1, Nat.zero_le _, rfl⟩⟩,
            Or.inr ⟨j, Or.inl ⟨d3, [], hd3, nil_mem_sublists _, rfl⟩⟩,
            Or.inl rfl,
            ⟨hD2_lt_X, hP1_lt_X, hD1_lt_X, hD1_lt_Z, hD2_inc_Z, hP1_inc_Z, hX_inc_Z,
             ⟨T.low_not_le_pair hd2, T.pair_not_le_low hd2⟩, hD2_inc_D1,
             ⟨T.pair_not_le_low hd1, T.low_not_le_pair hd1⟩⟩⟩
        · -- Every part d of j contains a point of part i c0 \ Z!
          have hAllHit : ∀ d, d < T.numParts j → ∃ x, T.part i c0 x = true ∧ T.part j d x = true ∧ B x = false := by
            intro d hd
            apply Classical.byContradiction
            intro hno; apply hMissCell
            refine ⟨d, hd, fun x hxc hxd => ?_⟩
            cases hzx : Z x; exact absurd ⟨x, hxc, hxd, by simp [B, hxc, hzx]⟩ hno; rfl
          by_cases hBne : ∃ x, B x = true
          · rcases T.hi_sat i c0 B hc0 hBne (fun x hx => by simp [B] at hx; exact hx.1) hAllHit with hBhi | ⟨dStar, hdStar, tStar, htStar, hSsub⟩
            · -- B ⊆ hiEx i c0 => Z ∈ U_{i, c0} ⊆ F! Contradiction!
              rcases mem_sublists_of_len_le2 (T.hiEx_len_le2 i c0 hc0) Z with ⟨sub, hs, hsub_iff⟩
              exfalso
              apply T.Z_not_eq_mem hnot (T.mem_family_of_memFi (MemFi.hi c0 sub hc0 hs))
              intro x
              rcases T.g_cover x with hg | h0 | h1 | h2
              · by_cases hpc : T.part i c0 x = true
                · have hne1 : x ≠ T.w i := T.g_elem_ne_w (i := i) hg
                  have hne2 : x ≠ T.w (cycNext i) := T.g_elem_ne_w (i := cycNext i) hg
                  simp only [hiSet, hpc, Bool.not_true, Bool.and_false, Bool.false_or, decide_eq_false hne1, decide_eq_false hne2, Bool.or_false]
                  cases hz : Z x
                  · cases he : sub.elem x
                    · rfl
                    · have hmx := elem_fin_iff.mp he
                      have hxe := mem_sublists_sub hs x hmx
                      have := (hsub_iff x hxe).mp hmx; rw [hz] at this; cases this
                  · have hBx : B x = true := by simp [B, hpc, hz]
                    exact (elem_fin_iff.mpr ((hsub_iff x (hBhi x hBx)).mpr hz)).symm
                · have hpf : T.part i c0 x = false := by cases hh : T.part i c0 x; rfl; exact absurd hh hpc
                  simp only [hiSet, hg, hpf, Bool.not_false, Bool.and_true, Bool.true_or, hOutside_in_Z x hg hpf]
              · rcases fin3_cases i 0 with h | h | h
                · rw [h0, h]; simp [hiSet, hwi]
                · rw [h0, h]; simp [hiSet, hwn]
                · rw [h0, h]; rw [T.hi_not_w_prev hc0 hs]; exact hZwl_f
              · rcases fin3_cases i 1 with h | h | h
                · rw [h1, h]; simp [hiSet, hwi]
                · rw [h1, h]; simp [hiSet, hwn]
                · rw [h1, h]; rw [T.hi_not_w_prev hc0 hs]; exact hZwl_f
              · rcases fin3_cases i 2 with h | h | h
                · rw [h2, h]; simp [hiSet, hwi]
                · rw [h2, h]; simp [hiSet, hwn]
                · rw [h2, h]; rw [T.hi_not_w_prev hc0 hs]; exact hZwl_f
            · -- rect fallback: S = lowSet j dStar tStar satisfies S ∩ part i c0 ⊆ B!
              -- Pick d', d'' distinct from dStar (numParts j >= 3)!
              rcases pick_two_other (T.numParts j) dStar (T.numParts_ge3 j) hdStar with ⟨d', d'', hd', hd'', h1s, h2s, h12'⟩
              let S := T.lowSet j dStar tStar
              let aSet := T.lowSet j d'' 0
              let bSet := T.pairSet j
              let Xset := T.hiSet j d' []
              have hS_in_Z : leSet S Z := fun x hx => by
                simp only [S, lowSet, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hx
                rcases hx with ⟨hxd, hnt⟩ | rfl
                · have hgx := T.part_sub_g j dStar x hdStar hxd
                  by_cases hpc : T.part i c0 x = true
                  · have := hSsub x hxd (elem_fin_false_iff.mp hnt) hpc; simp [B] at this; exact this.2
                  · exact hOutside_in_Z x hgx (by cases hh : T.part i c0 x; rfl; exact absurd hh hpc)
                · exact hwn
              have hS_lt_Z : ltSet S Z :=
                ltSet_of_le_witness hS_in_Z (T.w i) hwi (T.low_not_w_ne hdStar (cycNext_ne i).symm)
              have hS_lt_X : ltSet S Xset :=
                ltSet_of_le_witness (T.low_le_hi_of_ne hdStar hd' h1s.symm) (T.w l)
                  (by simp [Xset, hiSet, show l = cycNext j from (cycNext_next i).symm])
                  (by rw [show l = cycNext j from (cycNext_next i).symm]; exact T.low_not_w_ne hdStar (cycNext_ne j))
              have hA_lt_X : ltSet aSet Xset :=
                ltSet_of_le_witness (T.low_le_hi_of_ne hd'' hd' h12'.symm) (T.w l)
                  (by simp [Xset, hiSet, show l = cycNext j from (cycNext_next i).symm])
                  (by rw [show l = cycNext j from (cycNext_next i).symm]; exact T.low_not_w_ne hd'' (cycNext_ne j))
              rcases hAllHit d'' hd'' with ⟨zd'', hzd''c, hzd''d, hBzd''⟩
              have hZzd'' : Z zd'' = false := by simp [B, hzd''c] at hBzd''; exact hBzd''
              have hgzd'' := T.part_sub_g i c0 zd'' hc0 hzd''c
              have hB_lt_X : ltSet bSet Xset :=
                ltSet_of_le_witness T.pair_le_hi zd'' (T.hi_mem_other_part hd'' hd' h12'.symm hzd''d)
                  (by simp [bSet, pairSet, T.g_elem_ne_w hgzd''])
              have hA_inc_Z : incSet aSet Z :=
                incSet_of_witness zd'' (by simp [aSet, lowSet, hzd''d]) hZzd'' (T.w i) hwi
                  (T.low_not_w_ne hd'' (cycNext_ne i).symm)
              have hB_inc_Z : incSet bSet Z :=
                incSet_of_witness (T.w l) (by simp [bSet, pairSet, show l = cycNext j from (cycNext_next i).symm]) hZwl_f
                  (T.w i) hwi (by
                    simp [bSet, pairSet]; exact ⟨T.w_ne (cycNext_ne i).symm, by
                      rw [show cycNext j = l from cycNext_next i]; exact T.w_ne (cycPrev_ne i).symm⟩)
              have hX_inc_Z : incSet Xset Z :=
                incSet_of_witness (T.w l) (by simp [Xset, hiSet, show l = cycNext j from (cycNext_next i).symm]) hZwl_f
                  (T.w i) hwi (by
                    rw [show i = cycPrev j from (cycPrev_next i).symm]; exact T.hi_not_w_prev hd' (nil_mem_sublists _))
              have hA_inc_B : incSet aSet bSet := ⟨T.low_not_le_pair hd'', T.pair_not_le_low hd''⟩
              -- For aSet ⊥ S: need an element in S \ aSet! Use core_hit (j, dStar, c0)!
              have hc0' : c0 < T.numParts (cycPrev j) := by rw [cycPrev_next]; exact hc0
              rcases T.core_hit j dStar c0 hdStar hc0' with ⟨xs, hxsd, hxsnl, _, _⟩
              have hgxs := T.part_sub_g j dStar xs hdStar hxsd
              have hA_inc_S : incSet aSet S :=
                incSet_of_witness zd'' (by simp [aSet, lowSet, hzd''d])
                  (by simp [S, lowSet, T.part_false_of_ne hd'' hdStar h2s hzd''d, T.g_elem_ne_w hgzd''])
                  xs (T.low_mem_true hxsd hxsnl)
                  (by
                    simp only [aSet, lowSet, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
                    exact ⟨Or.inl (T.part_false_of_ne hdStar hd'' h2s.symm hxsd), T.g_elem_ne_w hgxs⟩)
              have hB_inc_S : incSet bSet S := ⟨T.pair_not_le_low hdStar, T.low_not_le_pair hdStar⟩
              exact ⟨aSet, bSet, S, Xset, Z,
                Or.inr ⟨j, Or.inl ⟨d'', 0, hd'', Nat.zero_le _, rfl⟩⟩,
                Or.inr ⟨j, Or.inr rfl⟩,
                Or.inr ⟨j, Or.inl ⟨dStar, tStar, hdStar, htStar, rfl⟩⟩,
                Or.inr ⟨j, Or.inl ⟨d', [], hd', nil_mem_sublists _, rfl⟩⟩,
                Or.inl rfl,
                ⟨hA_lt_X, hB_lt_X, hS_lt_X, hS_lt_Z, hA_inc_Z, hB_inc_Z, hX_inc_Z, hA_inc_B, hA_inc_S, hB_inc_S⟩⟩
          · -- B is empty => Z = hiSet i c0 [] ∈ F! Contradiction!
            exfalso
            apply T.Z_not_eq_mem hnot (T.mem_family_of_memFi (MemFi.hi c0 [] hc0 (nil_mem_sublists _)))
            intro x
            rcases T.g_cover x with hg | h0 | h1 | h2
            · by_cases hpc : T.part i c0 x = true
              · have hZx : Z x = false := by cases hh : Z x; rfl; exact absurd ⟨x, by simp [B, hpc, hh]⟩ hBne
                simp only [hiSet, hpc, Bool.not_true, Bool.and_false, hZx,
                           List.elem_nil, decide_eq_false (T.g_elem_ne_w (i := i) hg),
                           decide_eq_false (T.g_elem_ne_w (i := cycNext i) hg), Bool.or_false]
              · have hpf : T.part i c0 x = false := by cases hh : T.part i c0 x; rfl; exact absurd hh hpc
                simp only [hiSet, hg, hpf, Bool.not_false, Bool.and_true, Bool.true_or, hOutside_in_Z x hg hpf]
            · rcases fin3_cases i 0 with h | h | h
              · rw [h0, h]; simp [hiSet, hwi]
              · rw [h0, h]; simp [hiSet, hwn]
              · rw [h0, h]; rw [T.hi_not_w_prev hc0 (nil_mem_sublists _)]; exact hZwl_f
            · rcases fin3_cases i 1 with h | h | h
              · rw [h1, h]; simp [hiSet, hwi]
              · rw [h1, h]; simp [hiSet, hwn]
              · rw [h1, h]; rw [T.hi_not_w_prev hc0 (nil_mem_sublists _)]; exact hZwl_f
            · rcases fin3_cases i 2 with h | h | h
              · rw [h2, h]; simp [hiSet, hwi]
              · rw [h2, h]; simp [hiSet, hwn]
              · rw [h2, h]; rw [T.hi_not_w_prev hc0 (nil_mem_sublists _)]; exact hZwl_f

/-- `T.family` admits polarized N+-saturation witnesses for every missing `Z`. -/
theorem family_nplus_saturated_polar {Z : Fin n → Bool} (hnot : ¬ ∃ B ∈ T.family, SetEq Z B) :
    T.PolarSat Z := by
  cases h0 : Z (T.w 0) <;> cases h1 : Z (T.w 1) <;> cases h2 : Z (T.w 2)
  · exact T.sat_case1 hnot h0 h1 h2
  · exact T.sat_case2 (i := 2) hnot h2 h0 h1
  · exact T.sat_case2 (i := 1) hnot h1 h2 h0
  · exact T.sat_case3 (i := 1) hnot h1 h2
  · exact T.sat_case2 (i := 0) hnot h0 h1 h2
  · exact T.sat_case3 (i := 2) hnot h2 h0
  · exact T.sat_case3 (i := 0) hnot h0 h1
  · exact T.sat_case3 (i := 0) hnot h0 h1

/-- `T.family` is N+-saturated. -/
theorem family_nplus_saturated : isNPlusSaturated T.family := by
  refine ⟨T.family_nplus_free, fun Z hnot => ?_⟩
  rcases T.family_nplus_saturated_polar hnot with ⟨a, b, c, X, Y, ha, hb, hc, hX, hY, hnp⟩
  exact ⟨a, b, c, X, Y, T.lowMem_to_mem_cons ha, T.lowMem_to_mem_cons hb,
    T.lowMem_to_mem_cons hc, T.hiMem_to_mem_cons hX, T.hiMem_to_mem_cons hY, hnp⟩

end ThreePart

/-! ## Section 4: Square grid instance `sqPart k r` (n = k^2 + r + 3, 0 <= r < k) -/

theorem div_lt_two_cases {x k : Nat} (h : x < k * 2) : x / k = 0 ∨ x / k = 1 := by
  have hlt : x / k < 2 := Nat.div_lt_of_lt_mul h
  cases hq : x / k with
  | zero => exact Or.inl rfl
  | succ q =>
    cases q with
    | zero => exact Or.inr rfl
    | succ _ => rw [hq] at hlt; omega

theorem mod_cancel_k (k a b e : Nat) (hk : 1 ≤ k) (ha : a < k) (hb : b < k)
    (hm : (a + e) % k = (b + e) % k) : a = b := by
  have h1 : (a + e) % k = (a + e % k) % k := by rw [Nat.add_mod a e k, Nat.add_mod a (e % k) k, Nat.mod_mod]
  have h2 : (b + e) % k = (b + e % k) % k := by rw [Nat.add_mod b e k, Nat.add_mod b (e % k) k, Nat.mod_mod]
  have he : e % k < k := Nat.mod_lt _ (by omega)
  have hm' : (a + e % k) % k = (b + e % k) % k := by rw [← h1, ← h2, hm]
  have hda : (a + e % k) / k = 0 ∨ (a + e % k) / k = 1 := div_lt_two_cases (by omega)
  have hdb : (b + e % k) / k = 0 ∨ (b + e % k) / k = 1 := div_lt_two_cases (by omega)
  have ea := Nat.div_add_mod (a + e % k) k
  have eb := Nat.div_add_mod (b + e % k) k
  rcases hda with h0 | h1' <;> rcases hdb with h0' | h1''
  · rw [h0, Nat.mul_zero, Nat.zero_add] at ea; rw [h0', Nat.mul_zero, Nat.zero_add] at eb; omega
  · rw [h0, Nat.mul_zero, Nat.zero_add] at ea; rw [h1'', Nat.mul_one] at eb; omega
  · rw [h1', Nat.mul_one] at ea; rw [h0', Nat.mul_zero, Nat.zero_add] at eb; omega
  · rw [h1', Nat.mul_one] at ea; rw [h1'', Nat.mul_one] at eb; omega

theorem two_mod_at_most_two (k d t1 t2 t3 : Nat) (hk : 1 ≤ k)
    (h1 : t1 < k) (h2 : t2 < k) (h3 : t3 < k)
    (hm1 : (2 * t1) % k = d) (hm2 : (2 * t2) % k = d) (hm3 : (2 * t3) % k = d)
    (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3) : False := by
  have case_eq : ∀ a b, a < k → b < k → (2 * a) % k = (2 * b) % k → a ≠ b →
      2 * a + k = 2 * b ∨ 2 * b + k = 2 * a := by
    intro a b ha hb hmod hne
    have hda : 2 * a / k = 0 ∨ 2 * a / k = 1 := div_lt_two_cases (by omega)
    have hdb : 2 * b / k = 0 ∨ 2 * b / k = 1 := div_lt_two_cases (by omega)
    have ea := Nat.div_add_mod (2 * a) k
    have eb := Nat.div_add_mod (2 * b) k
    rw [hmod] at ea
    rcases hda with h0 | h1' <;> rcases hdb with h0' | h1''
    · rw [h0, Nat.mul_zero, Nat.zero_add] at ea; rw [h0', Nat.mul_zero, Nat.zero_add] at eb; omega
    · rw [h0, Nat.mul_zero, Nat.zero_add] at ea; rw [h1'', Nat.mul_one] at eb; omega
    · rw [h1', Nat.mul_one] at ea; rw [h0', Nat.mul_zero, Nat.zero_add] at eb; omega
    · rw [h1', Nat.mul_one] at ea; rw [h1'', Nat.mul_one] at eb; omega
  have c12 := case_eq t1 t2 h1 h2 (by rw [hm1, hm2]) h12
  have c13 := case_eq t1 t3 h1 h3 (by rw [hm1, hm3]) h13
  have c23 := case_eq t2 t3 h2 h3 (by rw [hm2, hm3]) h23
  omega

theorem two_mod_odd_inj (k t1 t2 : Nat) (hodd : k % 2 = 1)
    (h1 : t1 < k) (h2 : t2 < k) (hm : (2 * t1) % k = (2 * t2) % k) : t1 = t2 := by
  by_cases hne : t1 = t2
  · exact hne
  · exfalso
    have hda : 2 * t1 / k = 0 ∨ 2 * t1 / k = 1 := div_lt_two_cases (by omega)
    have hdb : 2 * t2 / k = 0 ∨ 2 * t2 / k = 1 := div_lt_two_cases (by omega)
    have ea := Nat.div_add_mod (2 * t1) k
    have eb := Nat.div_add_mod (2 * t2) k
    rw [hm] at ea
    rcases hda with h0 | h1' <;> rcases hdb with h0' | h1''
    · rw [h0, Nat.mul_zero, Nat.zero_add] at ea; rw [h0', Nat.mul_zero, Nat.zero_add] at eb; omega
    · rw [h0, Nat.mul_zero, Nat.zero_add] at ea; rw [h1'', Nat.mul_one] at eb; omega
    · rw [h1', Nat.mul_one] at ea; rw [h0', Nat.mul_zero, Nat.zero_add] at eb; omega
    · rw [h1', Nat.mul_one] at ea; rw [h1'', Nat.mul_one] at eb; omega

def sqExtrasFor (k r : Nat) (pred : Nat → Bool) : List (Fin (k * k + r + 3)) :=
  ((List.range r).filter pred).map (fun t =>
    if ht : t < r then ⟨k * k + t, by omega⟩ else ⟨0, by omega⟩)

theorem mem_sqExtrasFor {k r : Nat} {pred : Nat → Bool} {x : Fin (k * k + r + 3)} :
    x ∈ sqExtrasFor k r pred ↔ ∃ t, ∃ (_ : t < r), pred t = true ∧ x.val = k * k + t := by
  unfold sqExtrasFor
  simp only [List.mem_map, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨t, ⟨ht, hp⟩, rfl⟩
    refine ⟨t, ht, hp, ?_⟩
    simp [ht]
  · rintro ⟨t, ht, hp, hval⟩
    refine ⟨t, ⟨ht, hp⟩, ?_⟩
    apply Fin.ext
    simp [ht, hval]

theorem filter_len_le1_of_unique {r : Nat} {pred : Nat → Bool}
    (huniq : ∀ t1 t2, t1 < r → t2 < r → pred t1 = true → pred t2 = true → t1 = t2)
    (xs : List Nat) (hnd : xs.Nodup) (hlt : ∀ t ∈ xs, t < r) :
    (xs.filter pred).length ≤ 1 := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.nodup_cons] at hnd
    cases hp : pred a
    · rw [List.filter_cons_of_neg (by rw [hp]; decide)]
      exact ih hnd.2 (fun t ht => hlt t (List.mem_cons_of_mem a ht))
    · rw [List.filter_cons_of_pos hp, List.length_cons]
      have hnil : rest.filter pred = [] := by
        cases hrf : rest.filter pred
        · rfl
        · rename_i b bs
          have hb : b ∈ rest.filter pred := by rw [hrf]; exact List.mem_cons_self ..
          rw [List.mem_filter] at hb
          have heq := huniq a b (hlt a (List.mem_cons_self ..))
            (hlt b (List.mem_cons_of_mem a hb.1)) hp hb.2
          subst heq; exact absurd hb.1 hnd.1
      rw [hnil]; simp

theorem sqExtrasFor_len_le1_of_unique {k r : Nat} {pred : Nat → Bool}
    (huniq : ∀ t1 t2, t1 < r → t2 < r → pred t1 = true → pred t2 = true → t1 = t2) :
    (sqExtrasFor k r pred).length ≤ 1 := by
  unfold sqExtrasFor; rw [List.length_map]
  exact filter_len_le1_of_unique huniq (List.range r) List.nodup_range (fun t ht => List.mem_range.mp ht)

theorem sqExtrasFor_len_le2_of_at_most_two {k r : Nat} {pred : Nat → Bool}
    (h2 : ∀ t1 t2 t3, t1 < r → t2 < r → t3 < r →
      pred t1 = true → pred t2 = true → pred t3 = true → t1 = t2 ∨ t1 = t3 ∨ t2 = t3) :
    (sqExtrasFor k r pred).length ≤ 2 := by
  unfold sqExtrasFor; rw [List.length_map]
  have hlen : ∀ (xs : List Nat), xs.Nodup → (∀ t ∈ xs, t < r) →
      (xs.filter pred).length ≤ 2 := by
    intro xs hnd hlt
    induction xs with
    | nil => simp
    | cons a rest ih =>
      simp only [List.nodup_cons] at hnd
      cases hp : pred a
      · rw [List.filter_cons_of_neg (by rw [hp]; decide)]
        exact ih hnd.2 (fun t ht => hlt t (List.mem_cons_of_mem a ht))
      · rw [List.filter_cons_of_pos hp, List.length_cons]
        have hrest : ∀ (ys : List Nat), ys.Nodup → (∀ t ∈ ys, t < r ∧ t ≠ a) →
            (ys.filter pred).length ≤ 1 := by
          intro ys hynd hylt
          induction ys with
          | nil => simp
          | cons b ys' ihy =>
            simp only [List.nodup_cons] at hynd
            cases hpb : pred b
            · rw [List.filter_cons_of_neg (by rw [hpb]; decide)]
              exact ihy hynd.2 (fun t ht => hylt t (List.mem_cons_of_mem b ht))
            · rw [List.filter_cons_of_pos hpb, List.length_cons]
              cases hrf : ys'.filter pred
              · simp
              · rename_i c cs
                have hc : c ∈ ys'.filter pred := by rw [hrf]; exact List.mem_cons_self ..
                rw [List.mem_filter] at hc
                have ha := hlt a (List.mem_cons_self ..)
                have hb := hylt b (List.mem_cons_self ..)
                have hcc := hylt c (List.mem_cons_of_mem b hc.1)
                rcases h2 a b c ha hb.1 hcc.1 hp hpb hc.2 with h | h | h
                · exact absurd h.symm hb.2
                · exact absurd h.symm hcc.2
                · subst h; exact absurd hc.1 hynd.1
        have := hrest rest hnd.2 (fun t ht => ⟨hlt t (List.mem_cons_of_mem a ht), fun heq => by subst heq; exact hnd.1 ht⟩)
        omega
  exact hlen (List.range r) List.nodup_range (fun t ht => List.mem_range.mp ht)

theorem sqExtrasFor_len_eq0 {k r : Nat} {pred : Nat → Bool}
    (hnone : ∀ t, t < r → pred t = false) :
    (sqExtrasFor k r pred).length = 0 := by
  unfold sqExtrasFor
  rw [List.length_map]
  have hnil : (List.range r).filter pred = [] := by
    cases h : (List.range r).filter pred
    · rfl
    · rename_i a _
      have hm : a ∈ (List.range r).filter pred := by rw [h]; exact List.mem_cons_self ..
      rw [List.mem_filter, List.mem_range] at hm
      rw [hnone a hm.1] at hm; cases hm.2
  rw [hnil]; simp

def sqDiagPred (k d t : Nat) : Bool := decide ((2 * t) % k = d)
def sqSinglePred (c t : Nat) : Bool := decide (t = c)

def sqPartFn (k r : Nat) (i : Fin 3) (c : Nat) (x : Fin (k * k + r + 3)) : Bool :=
  if x.val < k * k then
    let row := x.val / k
    let col := x.val % k
    match i with
    | ⟨0, _⟩ => decide (col = c)
    | ⟨1, _⟩ => decide (row = c)
    | ⟨2, _⟩ => decide ((row + col) % k = c)
  else if x.val < k * k + r then
    let t := x.val - k * k
    match i with
    | ⟨0, _⟩ => decide (t = c)
    | ⟨1, _⟩ => decide (t = c)
    | ⟨2, _⟩ => decide ((2 * t) % k = c)
  else false

def sqExList (k r : Nat) (i : Fin 3) (c : Nat) : List (Fin (k * k + r + 3)) :=
  match i with
  | ⟨0, _⟩ => sqExtrasFor k r (sqSinglePred c)
  | ⟨1, _⟩ => sqExtrasFor k r (sqSinglePred c)
  | ⟨2, _⟩ => sqExtrasFor k r (sqDiagPred k c)

def sqPart (k r : Nat) (hk : 3 ≤ k) (hr : r < k) : ThreePart (k * k + r + 3) where
  w := fun i => ⟨k * k + r + i.val, by have := i.isLt; omega⟩
  w_inj := fun i j heq => Fin.ext (by
    have h := congrArg Fin.val heq; simp at h; omega)
  g := fun x => decide (x.val < k * k + r)
  g_cover := fun x => by
    by_cases h1 : x.val < k * k + r
    · exact Or.inl (decide_eq_true h1)
    · have hlt := x.isLt
      by_cases h2 : x.val = k * k + r
      · exact Or.inr (Or.inl (Fin.ext h2))
      · by_cases h3 : x.val = k * k + r + 1
        · exact Or.inr (Or.inr (Or.inl (Fin.ext h3)))
        · exact Or.inr (Or.inr (Or.inr (Fin.ext (by dsimp only; omega))))
  g_disj_w := fun i => by simp
  numParts := fun _ => k
  numParts_ge3 := fun _ => hk
  part := sqPartFn k r
  part_sub_g := fun i c x _ hx => by
    unfold sqPartFn at hx
    by_cases h1 : x.val < k * k
    · exact decide_eq_true (by omega)
    · by_cases h2 : x.val < k * k + r
      · exact decide_eq_true h2
      · simp [h1, h2] at hx
  part_cover := fun i x hg => by
    have hlt : x.val < k * k + r := of_decide_eq_true hg
    by_cases h1 : x.val < k * k
    · cases i with | mk v hv =>
      match v with
      | 0 => exact ⟨x.val % k, Nat.mod_lt _ (by omega), by simp [sqPartFn, h1]⟩
      | 1 => exact ⟨x.val / k, Nat.div_lt_of_lt_mul h1, by simp [sqPartFn, h1]⟩
      | 2 => exact ⟨(x.val / k + x.val % k) % k, Nat.mod_lt _ (by omega), by simp [sqPartFn, h1]⟩
    · cases i with | mk v hv =>
      match v with
      | 0 => exact ⟨x.val - k * k, by omega, by simp [sqPartFn, h1, hlt]⟩
      | 1 => exact ⟨x.val - k * k, by omega, by simp [sqPartFn, h1, hlt]⟩
      | 2 => exact ⟨(2 * (x.val - k * k)) % k, Nat.mod_lt _ (by omega), by simp [sqPartFn, h1, hlt]⟩
  part_disj := fun i c1 c2 x _ _ h1 h2 => by
    unfold sqPartFn at h1 h2
    by_cases ha : x.val < k * k
    · simp only [ha, ↓reduceIte] at h1 h2
      cases i with | mk v hv =>
      match v with
      | 0 | 1 | 2 =>
        have e1 := of_decide_eq_true h1; have e2 := of_decide_eq_true h2; omega
    · by_cases hb : x.val < k * k + r
      · simp only [ha, hb, ↓reduceIte] at h1 h2
        cases i with | mk v hv =>
        match v with
        | 0 | 1 | 2 =>
          have e1 := of_decide_eq_true h1; have e2 := of_decide_eq_true h2; omega
      · simp [ha, hb] at h1
  lowEx := sqExList k r
  hiEx := sqExList k r
  lowEx_in_part := fun i c x _ hx => by
    cases i with | mk v hv =>
    match v with
    | 0 =>
      rcases mem_sqExtrasFor.mp hx with ⟨t, ht, hp, hval⟩
      have ht' : t = c := of_decide_eq_true hp
      subst ht'
      simp [sqPartFn, hval, ht]
    | 1 =>
      rcases mem_sqExtrasFor.mp hx with ⟨t, ht, hp, hval⟩
      have ht' : t = c := of_decide_eq_true hp
      subst ht'
      simp [sqPartFn, hval, ht]
    | 2 =>
      rcases mem_sqExtrasFor.mp hx with ⟨t, ht, hp, hval⟩
      have ht' : (2 * t) % k = c := of_decide_eq_true hp
      simp [sqPartFn, hval, ht', ht]
  hiEx_in_part := fun i c x _ hx => by
    cases i with | mk v hv =>
    match v with
    | 0 =>
      rcases mem_sqExtrasFor.mp hx with ⟨t, ht, hp, hval⟩
      have ht' : t = c := of_decide_eq_true hp
      subst ht'
      simp [sqPartFn, hval, ht]
    | 1 =>
      rcases mem_sqExtrasFor.mp hx with ⟨t, ht, hp, hval⟩
      have ht' : t = c := of_decide_eq_true hp
      subst ht'
      simp [sqPartFn, hval, ht]
    | 2 =>
      rcases mem_sqExtrasFor.mp hx with ⟨t, ht, hp, hval⟩
      have ht' : (2 * t) % k = c := of_decide_eq_true hp
      simp [sqPartFn, hval, ht', ht]
  hiEx_len_le2 := fun i c _ => by
    cases i with | mk v hv =>
    match v with
    | 0 | 1 =>
      have h1 := sqExtrasFor_len_le1_of_unique (k := k) (r := r) (pred := sqSinglePred c)
        (fun t1 t2 _ _ h1 h2 => by have := of_decide_eq_true h1; have := of_decide_eq_true h2; omega)
      exact Nat.le_trans h1 (by decide)
    | 2 =>
      exact sqExtrasFor_len_le2_of_at_most_two (k := k) (r := r) (pred := sqDiagPred k c)
        (fun t1 t2 t3 h1 h2 h3 m1 m2 m3 => by
          by_cases e12 : t1 = t2; exact Or.inl e12
          by_cases e13 : t1 = t3; exact Or.inr (Or.inl e13)
          by_cases e23 : t2 = t3; exact Or.inr (Or.inr e23)
          exact False.elim (two_mod_at_most_two k c t1 t2 t3 (by omega) (by omega) (by omega) (by omega)
            (of_decide_eq_true m1) (of_decide_eq_true m2) (of_decide_eq_true m3) e12 e13 e23))
  core_clean := fun i c hc => by
    have cell : ∀ row col, row < k → col < k →
        ∃ x : Fin (k * k + r + 3), x.val < k * k ∧ x.val / k = row ∧ x.val % k = col := by
      intro row col hr' hc'
      have hlt : row * k + col < k * k := by
        have := Nat.mul_le_mul_right k (show row + 1 ≤ k by omega)
        rw [Nat.succ_mul] at this; omega
      exact ⟨⟨row * k + col, by omega⟩, hlt,
        by dsimp only; rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hc', Nat.zero_add],
        by dsimp only; rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc']⟩
    cases i with | mk v hv =>
    match v with
    | 0 =>
      rcases cell 0 c (by omega) hc with ⟨x, hlt, _, hmod⟩
      refine ⟨x, by simp [sqPartFn, hlt, hmod], ?_, ?_⟩ <;>
        (intro hm; rcases mem_sqExtrasFor.mp hm with ⟨t, _, _, hval⟩; omega)
    | 1 =>
      rcases cell c 0 hc (by omega) with ⟨x, hlt, hdiv, _⟩
      refine ⟨x, by simp [sqPartFn, hlt, hdiv], ?_, ?_⟩ <;>
        (intro hm; rcases mem_sqExtrasFor.mp hm with ⟨t, _, _, hval⟩; omega)
    | 2 =>
      rcases cell 0 c (by omega) hc with ⟨x, hlt, hdiv, hmod⟩
      refine ⟨x, by simp [sqPartFn, hlt, hdiv, hmod, Nat.mod_eq_of_lt hc], ?_, ?_⟩ <;>
        (intro hm; rcases mem_sqExtrasFor.mp hm with ⟨t, _, _, hval⟩; omega)
  core_hit := fun i c d hc hd => by
    have cell : ∀ row col, row < k → col < k →
        ∃ x : Fin (k * k + r + 3), x.val < k * k ∧ x.val / k = row ∧ x.val % k = col := by
      intro row col hr' hc'
      have hlt : row * k + col < k * k := by
        have := Nat.mul_le_mul_right k (show row + 1 ≤ k by omega)
        rw [Nat.succ_mul] at this; omega
      exact ⟨⟨row * k + col, by omega⟩, hlt,
        by dsimp only; rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hc', Nat.zero_add],
        by dsimp only; rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc']⟩
    have not_ex : ∀ (j : Fin 3) (c' : Nat) (x : Fin (k * k + r + 3)), x.val < k * k → x ∉ sqExList k r j c' := by
      intro j c' x hlt hm
      cases j with | mk v hv =>
      match v with
      | 0 | 1 | 2 => rcases mem_sqExtrasFor.mp hm with ⟨t, _, _, hval⟩; omega
    cases i with | mk v hv =>
    match v with
    | 0 =>
      -- i=0 (col c), prev=2 (diag d): pick row = (d + k - c) % k!
      let row := (d + k - c) % k
      have hrow : row < k := Nat.mod_lt _ (by omega)
      rcases cell row c hrow hc with ⟨x, hlt, hdiv, hmod⟩
      have hsum : (row + c) % k = d := by
        have h1 : (row + c) % k = (d + k - c + c) % k := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [h1, show d + k - c + c = d + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hd]
      exact ⟨x, by simp [sqPartFn, hlt, hmod], not_ex 0 c x hlt,
             by simp [cycPrev, sqPartFn, hlt, hdiv, hmod, hsum], not_ex 2 d x hlt⟩
    | 1 =>
      -- i=1 (row c), prev=0 (col d): pick (c, d)!
      rcases cell c d hc hd with ⟨x, hlt, hdiv, hmod⟩
      exact ⟨x, by simp [sqPartFn, hlt, hdiv], not_ex 1 c x hlt,
             by simp [cycPrev, sqPartFn, hlt, hmod], not_ex 0 d x hlt⟩
    | 2 =>
      -- i=2 (diag c), prev=1 (row d): pick col = (c + k - d) % k!
      let col := (c + k - d) % k
      have hcol : col < k := Nat.mod_lt _ (by omega)
      rcases cell d col hd hcol with ⟨x, hlt, hdiv, hmod⟩
      have hsum : (d + col) % k = c := by
        have h1 : (d + col) % k = (d + (c + k - d)) % k := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [h1, show d + (c + k - d) = c + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hc]
      exact ⟨x, by simp [sqPartFn, hlt, hdiv, hmod, hsum], not_ex 2 c x hlt,
             by simp [cycPrev, sqPartFn, hlt, hdiv], not_ex 1 d x hlt⟩
  low_cover := fun i c d x y hc hd hxc hyc hxd hyd hne => by
    -- If either x or y is an extra (>= k*k), it is in lowEx i c!
    by_cases hxex : k * k ≤ x.val
    · left
      have hxlt : x.val < k * k + r := by
        unfold sqPartFn at hxc; by_cases h : x.val < k * k + r; exact h
        simp [show ¬ x.val < k * k by omega, h] at hxc
      unfold sqPartFn at hxc; simp only [show ¬ x.val < k * k by omega, hxlt, ↓reduceIte] at hxc
      cases i with | mk v hv =>
      match v with
      | 0 => exact mem_sqExtrasFor.mpr ⟨x.val - k * k, by omega, hxc, by omega⟩
      | 1 => exact mem_sqExtrasFor.mpr ⟨x.val - k * k, by omega, hxc, by omega⟩
      | 2 => exact mem_sqExtrasFor.mpr ⟨x.val - k * k, by omega, hxc, by omega⟩
    · by_cases hyex : k * k ≤ y.val
      · right
        have hylt : y.val < k * k + r := by
          unfold sqPartFn at hyc; by_cases h : y.val < k * k + r; exact h
          simp [show ¬ y.val < k * k by omega, h] at hyc
        unfold sqPartFn at hyc; simp only [show ¬ y.val < k * k by omega, hylt, ↓reduceIte] at hyc
        cases i with | mk v hv =>
        match v with
        | 0 => exact mem_sqExtrasFor.mpr ⟨y.val - k * k, by omega, hyc, by omega⟩
        | 1 => exact mem_sqExtrasFor.mpr ⟨y.val - k * k, by omega, hyc, by omega⟩
        | 2 => exact mem_sqExtrasFor.mpr ⟨y.val - k * k, by omega, hyc, by omega⟩
      · -- Both x and y are grid cells (< k*k), so their coordinates agree => x = y!
        exfalso; apply hne; apply Fin.ext
        have hxlt : x.val < k * k := by omega
        have hylt : y.val < k * k := by omega
        have hxa := Nat.div_add_mod x.val k
        have hya := Nat.div_add_mod y.val k
        unfold sqPartFn at hxc hyc hxd hyd
        simp only [hxlt, hylt, ↓reduceIte] at hxc hyc hxd hyd
        cases i with | mk v hv =>
        match v with
        | 0 =>
          have e1 := of_decide_eq_true hxc; have e2 := of_decide_eq_true hyc
          have e3 := of_decide_eq_true hxd; have e4 := of_decide_eq_true hyd
          have hrx : x.val / k < k := Nat.div_lt_of_lt_mul hxlt
          have hry : y.val / k < k := Nat.div_lt_of_lt_mul hylt
          have hmod_eq : x.val / k = y.val / k :=
            mod_cancel_k k (x.val / k) (y.val / k) c (by omega) hrx hry (by
              rw [← e1, e3, ← e4, e2]; rw [e1])
          rw [← hxa, ← hya, hmod_eq, e1, e2]
        | 1 =>
          have e1 := of_decide_eq_true hxc; have e2 := of_decide_eq_true hyc
          have e3 := of_decide_eq_true hxd; have e4 := of_decide_eq_true hyd
          rw [← hxa, ← hya, e1, e2, e3, e4]
        | 2 =>
          have e1 := of_decide_eq_true hxc; have e2 := of_decide_eq_true hyc
          have e3 := of_decide_eq_true hxd; have e4 := of_decide_eq_true hyd
          have hcx : x.val % k < k := Nat.mod_lt _ (by omega)
          have hcy : y.val % k < k := Nat.mod_lt _ (by omega)
          have hmod_eq : x.val % k = y.val % k :=
            mod_cancel_k k (x.val % k) (y.val % k) d (by omega) hcx hcy (by
              rw [Nat.add_comm (x.val % k) d, Nat.add_comm (y.val % k) d, ← e3, e1, ← e2, e4]; rw [e3])
          rw [← hxa, ← hya, e3, e4, hmod_eq]
  hi_sat := fun i c B hc _ hBsub hBall => by
    by_cases hAllEx : ∀ x, B x = true → k * k ≤ x.val
    · left
      intro x hBx
      have hxc := hBsub x hBx
      have hxex := hAllEx x hBx
      have hxlt : x.val < k * k + r := by
        unfold sqPartFn at hxc; by_cases h : x.val < k * k + r; exact h
        simp [show ¬ x.val < k * k by omega, h] at hxc
      unfold sqPartFn at hxc; simp only [show ¬ x.val < k * k by omega, hxlt, ↓reduceIte] at hxc
      cases i with | mk v hv =>
      match v with
      | 0 => exact mem_sqExtrasFor.mpr ⟨x.val - k * k, by omega, hxc, by omega⟩
      | 1 => exact mem_sqExtrasFor.mpr ⟨x.val - k * k, by omega, hxc, by omega⟩
      | 2 => exact mem_sqExtrasFor.mpr ⟨x.val - k * k, by omega, hxc, by omega⟩
    · right
      have hex_grid : ∃ x, B x = true ∧ x.val < k * k := by
        apply Classical.byContradiction
        intro hno; apply hAllEx; intro x hBx
        by_cases h : k * k ≤ x.val; exact h
        exact absurd ⟨x, hBx, by omega⟩ hno
      rcases hex_grid with ⟨x0, hBx0, hx0lt⟩
      have hx0c := hBsub x0 hBx0
      have huniq_grid : ∀ d z, d < k → sqPartFn k r i c z = true →
          sqPartFn k r (cycNext i) d z = true → sqPartFn k r (cycNext i) d x0 = true →
          z.val < k * k → z = x0 := by
        intro d z _ hzc hzd hx0d hzlt
        apply Fin.ext
        have hza := Nat.div_add_mod z.val k
        have hxa := Nat.div_add_mod x0.val k
        unfold sqPartFn at hzc hzd hx0c hx0d
        simp only [hzlt, hx0lt, ↓reduceIte] at hzc hzd hx0c hx0d
        cases i with | mk v hv =>
        match v with
        | 0 =>
          have e1 := of_decide_eq_true hzc; have e2 := of_decide_eq_true hx0c
          have e3 := of_decide_eq_true hzd; have e4 := of_decide_eq_true hx0d
          rw [← hza, ← hxa, e1, e2, e3, e4]
        | 1 =>
          have e1 := of_decide_eq_true hzc; have e2 := of_decide_eq_true hx0c
          have e3 := of_decide_eq_true hzd; have e4 := of_decide_eq_true hx0d
          have hcm : z.val % k = x0.val % k :=
            mod_cancel_k k (z.val % k) (x0.val % k) c (by omega)
              (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
              (by rw [Nat.add_comm _ c, Nat.add_comm _ c, ← e1, e3, ← e4, e2]; rw [e1])
          rw [← hza, ← hxa, e1, e2, hcm]
        | 2 =>
          have e1 := of_decide_eq_true hzc; have e2 := of_decide_eq_true hx0c
          have e3 := of_decide_eq_true hzd; have e4 := of_decide_eq_true hx0d
          have hrm : z.val / k = x0.val / k :=
            mod_cancel_k k (z.val / k) (x0.val / k) d (by omega)
              (Nat.div_lt_of_lt_mul hzlt) (Nat.div_lt_of_lt_mul hx0lt)
              (by rw [← e3, e1, ← e2, e4]; rw [e3])
          rw [← hza, ← hxa, hrm, e3, e4]
      have hx0_cover : ∃ d, d < k ∧ sqPartFn k r (cycNext i) d x0 = true := by
        cases i with | mk v hv =>
        match v with
        | 0 => exact ⟨x0.val / k, Nat.div_lt_of_lt_mul hx0lt, by simp [cycNext, sqPartFn, hx0lt]⟩
        | 1 => exact ⟨(x0.val / k + x0.val % k) % k, Nat.mod_lt _ (by omega), by simp [cycNext, sqPartFn, hx0lt]⟩
        | 2 => exact ⟨x0.val % k, Nat.mod_lt _ (by omega), by simp [cycNext, sqPartFn, hx0lt]⟩
      rcases hx0_cover with ⟨d0, hd0, hx0d0⟩
      refine ⟨d0, hd0, (sqExList k r (cycNext i) d0).length, Nat.le_refl _, fun z hzd hznl hzc => ?_⟩
      rw [take_len_eq] at hznl
      have hzlt : z.val < k * k := by
        by_cases h : z.val < k * k; exact h
        exfalso; apply hznl
        have hzlt' : z.val < k * k + r := by
          unfold sqPartFn at hzd; by_cases h' : z.val < k * k + r; exact h'
          simp [h, h'] at hzd
        unfold sqPartFn at hzd; simp only [h, hzlt', ↓reduceIte] at hzd
        cases hi' : cycNext i with | mk v hv =>
        rw [hi'] at hzd
        match v with
        | 0 => exact mem_sqExtrasFor.mpr ⟨z.val - k * k, by omega, hzd, by omega⟩
        | 1 => exact mem_sqExtrasFor.mpr ⟨z.val - k * k, by omega, hzd, by omega⟩
        | 2 => exact mem_sqExtrasFor.mpr ⟨z.val - k * k, by omega, hzd, by omega⟩
      have heq := huniq_grid d0 z hd0 hzc hzd hx0d0 hzlt
      rw [heq]; exact hBx0

/-- Size bound for `sqPart k r` (`n = k^2 + r + 3`, `0 <= r < k`). -/
theorem sqPart_length_le (k r : Nat) (hk : 3 ≤ k) (hr : r < k) :
    let F := (sqPart k r hk hr).family
    F.length ≤ 15 * k + 10 + (if k % 2 = 0 then k / 2 else 0) ∧
    (k % 2 = 1 → F.length ≤ 15 * k + 10) ∧
    (r = 0 → F.length ≤ 6 * k + 8) := by
  have hsingle_len : ∀ c, c < k → (sqExtrasFor k r (sqSinglePred c)).length = if c < r then 1 else 0 := by
    intro c hc
    by_cases hcr : c < r
    · simp only [hcr, ↓reduceIte]
      have hle := sqExtrasFor_len_le1_of_unique (k := k) (r := r) (pred := sqSinglePred c)
        (fun t1 t2 _ _ h1 h2 => by have := of_decide_eq_true h1; have := of_decide_eq_true h2; omega)
      have hne : sqExtrasFor k r (sqSinglePred c) ≠ [] := by
        intro he
        have hm : (⟨k * k + c, by omega⟩ : Fin (k * k + r + 3)) ∈ sqExtrasFor k r (sqSinglePred c) :=
          mem_sqExtrasFor.mpr ⟨c, hcr, by simp [sqSinglePred], rfl⟩
        rw [he] at hm; cases hm
      cases hl : (sqExtrasFor k r (sqSinglePred c)).length
      · exact absurd (List.eq_nil_of_length_eq_zero hl) hne
      · omega
    · simp only [hcr, ↓reduceIte]
      exact sqExtrasFor_len_eq0 (fun t ht => by simp [sqSinglePred]; omega)
  have h0_sum : ((List.range k).map (fun c =>
      (sqExList k r 0 c).length + 1 + 2 ^ (sqExList k r 0 c).length)).sum = 2 * k + 2 * r := by
    have hpt : ∀ c, c < k → (sqExList k r 0 c).length + 1 + 2 ^ (sqExList k r 0 c).length =
        2 + 2 * (if c < r then 1 else 0) := by
      intro c hc; simp only [sqExList, hsingle_len c hc]; split <;> decide
    have h1 := sum_range_le_sum k
      (fun c => (sqExList k r 0 c).length + 1 + 2 ^ (sqExList k r 0 c).length)
      (fun c => 2 + 2 * (if c < r then 1 else 0)) (fun c hc => by rw [hpt c hc]; exact Nat.le_refl _)
    have h2 := sum_range_le_sum k
      (fun c => 2 + 2 * (if c < r then 1 else 0))
      (fun c => (sqExList k r 0 c).length + 1 + 2 ^ (sqExList k r 0 c).length) (fun c hc => by rw [hpt c hc]; exact Nat.le_refl _)
    have heq : ((List.range k).map (fun c =>
        (sqExList k r 0 c).length + 1 + 2 ^ (sqExList k r 0 c).length)).sum =
        ((List.range k).map (fun c => 2 + 2 * (if c < r then 1 else 0))).sum := Nat.le_antisymm h1 h2
    rw [heq, sum_range_add, sum_range_eq_const k 2 _ (fun _ _ => rfl)]
    have hif_sum : ∀ m, ((List.range m).map (fun c => 2 * (if c < r then 1 else 0))).sum = 2 * min m r := by
      intro m
      induction m with
      | zero => simp
      | succ m' ih =>
        rw [List.range_succ, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, ih]
        split <;> omega
    rw [hif_sum k, Nat.min_eq_right (Nat.le_of_lt hr)]
    omega
  have h1_sum : ((List.range k).map (fun c =>
      (sqExList k r 1 c).length + 1 + 2 ^ (sqExList k r 1 c).length)).sum = 2 * k + 2 * r := by
    have : (fun c => (sqExList k r 1 c).length + 1 + 2 ^ (sqExList k r 1 c).length) =
           (fun c => (sqExList k r 0 c).length + 1 + 2 ^ (sqExList k r 0 c).length) := rfl
    rw [this]; exact h0_sum
  have hdiag_len_le : ∀ d, (sqExList k r 2 d).length ≤ if k % 2 = 0 then 2 else 1 := by
    intro d
    by_cases hev : k % 2 = 0
    · simp only [hev, ↓reduceIte]
      exact sqExtrasFor_len_le2_of_at_most_two (k := k) (r := r) (pred := sqDiagPred k d)
        (fun t1 t2 t3 h1 h2 h3 m1 m2 m3 => by
          by_cases e12 : t1 = t2; exact Or.inl e12
          by_cases e13 : t1 = t3; exact Or.inr (Or.inl e13)
          by_cases e23 : t2 = t3; exact Or.inr (Or.inr e23)
          exact False.elim (two_mod_at_most_two k d t1 t2 t3 (by omega) (by omega) (by omega) (by omega)
            (of_decide_eq_true m1) (of_decide_eq_true m2) (of_decide_eq_true m3) e12 e13 e23))
    · simp only [hev, ↓reduceIte]
      have hodd : k % 2 = 1 := by omega
      exact sqExtrasFor_len_le1_of_unique (k := k) (r := r) (pred := sqDiagPred k d)
        (fun t1 t2 h1 h2 m1 m2 => two_mod_odd_inj k t1 t2 hodd (by omega) (by omega)
          (by rw [of_decide_eq_true m1, of_decide_eq_true m2]))
  have h2_sum_7k : ((List.range k).map (fun c =>
      (sqExList k r 2 c).length + 1 + 2 ^ (sqExList k r 2 c).length)).sum ≤ 7 * k := by
    calc _ ≤ k * 7 := sum_range_le_mul k 7 _ (fun c _ => by
           have hl := hdiag_len_le c
           have hle2 : (sqExList k r 2 c).length ≤ 2 := by split at hl <;> omega
           match (sqExList k r 2 c).length, hle2 with | 0, _ | 1, _ | 2, _ => decide)
      _ = 7 * k := Nat.mul_comm k 7
  have hF_eq : (sqPart k r hk hr).family.length =
      8 + (2 * k + 2 * r) + (2 * k + 2 * r) +
      ((List.range k).map (fun c => (sqExList k r 2 c).length + 1 + 2 ^ (sqExList k r 2 c).length)).sum := by
    simp only [ThreePart.length_family, ThreePart.length_FiList]
    change 2 + (2 + ((List.range k).map (fun c => (sqExList k r 0 c).length + 1 + 2 ^ (sqExList k r 0 c).length)).sum) +
           (2 + ((List.range k).map (fun c => (sqExList k r 1 c).length + 1 + 2 ^ (sqExList k r 1 c).length)).sum) +
           (2 + ((List.range k).map (fun c => (sqExList k r 2 c).length + 1 + 2 ^ (sqExList k r 2 c).length)).sum) = _
    rw [h0_sum, h1_sum]; omega
  refine ⟨by omega, fun _ => by omega, fun hr0 => ?_⟩
  subst hr0
  have h2_zero : ((List.range k).map (fun c =>
      (sqExList k 0 2 c).length + 1 + 2 ^ (sqExList k 0 2 c).length)).sum = 2 * k := by
    have hz : ∀ c, c < k → (sqExList k 0 2 c).length + 1 + 2 ^ (sqExList k 0 2 c).length = 2 := by
      intro c _
      have := sqExtrasFor_len_eq0 (k := k) (r := 0) (pred := sqDiagPred k c) (fun _ ht => by omega)
      simp [sqExList, this]
    rw [sum_range_eq_const k 2 _ hz, Nat.mul_comm]
  rw [hF_eq, h2_zero]; omega

/-! ## Section 5: Rectangular grid instance `rectPart k s` (n = k*(k+1) + s + 3, 0 <= s <= k) -/

def rectExtrasFor (k s : Nat) (pred : Nat → Bool) : List (Fin (k * (k + 1) + s + 3)) :=
  ((List.range s).filter pred).map (fun t =>
    if ht : t < s then ⟨k * (k + 1) + t, by omega⟩ else ⟨0, by omega⟩)

theorem mem_rectExtrasFor {k s : Nat} {pred : Nat → Bool} {x : Fin (k * (k + 1) + s + 3)} :
    x ∈ rectExtrasFor k s pred ↔ ∃ t, ∃ (_ : t < s), pred t = true ∧ x.val = k * (k + 1) + t := by
  unfold rectExtrasFor
  simp only [List.mem_map, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨t, ⟨ht, hp⟩, rfl⟩; exact ⟨t, ht, hp, by simp [ht]⟩
  · rintro ⟨t, ht, hp, hval⟩; exact ⟨t, ⟨ht, hp⟩, Fin.ext (by simp [ht, hval])⟩

theorem rectExtrasFor_len_le1_of_unique {k s : Nat} {pred : Nat → Bool}
    (huniq : ∀ t1 t2, t1 < s → t2 < s → pred t1 = true → pred t2 = true → t1 = t2) :
    (rectExtrasFor k s pred).length ≤ 1 := by
  unfold rectExtrasFor; rw [List.length_map]
  exact filter_len_le1_of_unique huniq (List.range s) List.nodup_range (fun t ht => List.mem_range.mp ht)

theorem rectExtrasFor_len_le2_of_at_most_two {k s : Nat} {pred : Nat → Bool}
    (h2 : ∀ t1 t2 t3, t1 < s → t2 < s → t3 < s →
      pred t1 = true → pred t2 = true → pred t3 = true → t1 = t2 ∨ t1 = t3 ∨ t2 = t3) :
    (rectExtrasFor k s pred).length ≤ 2 := by
  unfold rectExtrasFor; rw [List.length_map]
  have hlen : ∀ (xs : List Nat), xs.Nodup → (∀ t ∈ xs, t < s) → (xs.filter pred).length ≤ 2 := by
    intro xs hnd hlt
    induction xs with
    | nil => simp
    | cons a rest ih =>
      simp only [List.nodup_cons] at hnd
      cases hp : pred a
      · rw [List.filter_cons_of_neg (by rw [hp]; decide)]
        exact ih hnd.2 (fun t ht => hlt t (List.mem_cons_of_mem a ht))
      · rw [List.filter_cons_of_pos hp, List.length_cons]
        have hrest : ∀ (ys : List Nat), ys.Nodup → (∀ t ∈ ys, t < s ∧ t ≠ a) → (ys.filter pred).length ≤ 1 := by
          intro ys hynd hylt
          induction ys with
          | nil => simp
          | cons b ys' ihy =>
            simp only [List.nodup_cons] at hynd
            cases hpb : pred b
            · rw [List.filter_cons_of_neg (by rw [hpb]; decide)]
              exact ihy hynd.2 (fun t ht => hylt t (List.mem_cons_of_mem b ht))
            · rw [List.filter_cons_of_pos hpb, List.length_cons]
              cases hrf : ys'.filter pred
              · simp
              · rename_i c cs
                have hc : c ∈ ys'.filter pred := by rw [hrf]; exact List.mem_cons_self ..
                rw [List.mem_filter] at hc
                have ha := hlt a (List.mem_cons_self ..)
                have hb := hylt b (List.mem_cons_self ..)
                have hcc := hylt c (List.mem_cons_of_mem b hc.1)
                rcases h2 a b c ha hb.1 hcc.1 hp hpb hc.2 with h | h | h
                · exact absurd h.symm hb.2
                · exact absurd h.symm hcc.2
                · subst h; exact absurd hc.1 hynd.1
        have := hrest rest hnd.2 (fun t ht => ⟨hlt t (List.mem_cons_of_mem a ht), fun heq => by subst heq; exact hnd.1 ht⟩)
        omega
  exact hlen (List.range s) List.nodup_range (fun t ht => List.mem_range.mp ht)

theorem rectExtrasFor_len_eq0 {k s : Nat} {pred : Nat → Bool}
    (hnone : ∀ t, t < s → pred t = false) :
    (rectExtrasFor k s pred).length = 0 := by
  unfold rectExtrasFor; rw [List.length_map]
  have hnil : (List.range s).filter pred = [] := by
    cases h : (List.range s).filter pred
    · rfl
    · rename_i a _
      have hm : a ∈ (List.range s).filter pred := by rw [h]; exact List.mem_cons_self ..
      rw [List.mem_filter, List.mem_range] at hm
      rw [hnone a hm.1] at hm; cases hm.2
  rw [hnil]; simp

def rectRightCell (k s r : Nat) (_hk : 3 ≤ k) : Fin (k * (k + 1) + s + 3) :=
  if hr : r < k then
    ⟨r * (k + 1) + k, by
      have := Nat.mul_le_mul_right (k + 1) (show r + 1 ≤ k by omega)
      rw [Nat.succ_mul] at this; omega⟩
  else ⟨0, by omega⟩

theorem rectRightCell_props {k s r : Nat} (hk : 3 ≤ k) (hr : r < k) :
    let x := rectRightCell k s r hk
    x.val < k * (k + 1) ∧ x.val / (k + 1) = r ∧ x.val % (k + 1) = k := by
  have hlt : r * (k + 1) + k < k * (k + 1) := by
    have := Nat.mul_le_mul_right (k + 1) (show r + 1 ≤ k by omega)
    rw [Nat.succ_mul] at this; omega
  have hdiv : (r * (k + 1) + k) / (k + 1) = r := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hmod : (r * (k + 1) + k) % (k + 1) = k := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  simp [rectRightCell, hr, hlt, hdiv, hmod]

def rectPartFn (k s : Nat) (i : Fin 3) (c : Nat) (x : Fin (k * (k + 1) + s + 3)) : Bool :=
  if x.val < k * (k + 1) then
    let row := x.val / (k + 1)
    let col := x.val % (k + 1)
    match i with
    | ⟨0, _⟩ => decide (col = c)
    | ⟨1, _⟩ => decide (row = c)
    | ⟨2, _⟩ => decide ((row + col) % k = c)
  else if x.val < k * (k + 1) + s then
    let t := x.val - k * (k + 1)
    match i with
    | ⟨0, _⟩ => decide (t = c)
    | ⟨1, _⟩ => decide (t = c)
    | ⟨2, _⟩ => decide ((2 * t) % k = c)
  else false

def rectLowEx (k s : Nat) (hk : 3 ≤ k) (i : Fin 3) (c : Nat) : List (Fin (k * (k + 1) + s + 3)) :=
  match i with
  | ⟨0, _⟩ => rectExtrasFor k s (sqSinglePred c)
  | ⟨1, _⟩ => rectExtrasFor k s (sqSinglePred c)
  | ⟨2, _⟩ => rectRightCell k s c hk :: rectExtrasFor k s (sqDiagPred k c)

def rectHiEx (k s : Nat) (hk : 3 ≤ k) (i : Fin 3) (c : Nat) : List (Fin (k * (k + 1) + s + 3)) :=
  match i with
  | ⟨0, _⟩ => rectExtrasFor k s (sqSinglePred c)
  | ⟨1, _⟩ => rectRightCell k s c hk :: rectExtrasFor k s (sqSinglePred c)
  | ⟨2, _⟩ => rectExtrasFor k s (sqDiagPred k c)

def rectPart (k s : Nat) (hk : 3 ≤ k) (hs : s ≤ k) : ThreePart (k * (k + 1) + s + 3) where
  w := fun i => ⟨k * (k + 1) + s + i.val, by have := i.isLt; omega⟩
  w_inj := fun i j heq => Fin.ext (by have h := congrArg Fin.val heq; simp at h; omega)
  g := fun x => decide (x.val < k * (k + 1) + s)
  g_cover := fun x => by
    by_cases h1 : x.val < k * (k + 1) + s
    · exact Or.inl (decide_eq_true h1)
    · have hlt := x.isLt
      by_cases h2 : x.val = k * (k + 1) + s
      · exact Or.inr (Or.inl (Fin.ext h2))
      · by_cases h3 : x.val = k * (k + 1) + s + 1
        · exact Or.inr (Or.inr (Or.inl (Fin.ext h3)))
        · exact Or.inr (Or.inr (Or.inr (Fin.ext (by dsimp only; omega))))
  g_disj_w := fun i => by simp
  numParts := fun i => match i with | ⟨0, _⟩ => k + 1 | ⟨1, _⟩ => k | ⟨2, _⟩ => k
  numParts_ge3 := fun i => by cases i with | mk v hv => match v with | 0 | 1 | 2 => simp; omega
  part := rectPartFn k s
  part_sub_g := fun i c x _ hx => by
    unfold rectPartFn at hx
    by_cases h1 : x.val < k * (k + 1)
    · exact decide_eq_true (by omega)
    · by_cases h2 : x.val < k * (k + 1) + s
      · exact decide_eq_true h2
      · simp [h1, h2] at hx
  part_cover := fun i x hg => by
    have hlt : x.val < k * (k + 1) + s := of_decide_eq_true hg
    by_cases h1 : x.val < k * (k + 1)
    · cases i with | mk v hv =>
      match v with
      | 0 => exact ⟨x.val % (k + 1), Nat.mod_lt _ (by omega), by simp [rectPartFn, h1]⟩
      | 1 => exact ⟨x.val / (k + 1), Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq h1 (Nat.mul_comm k (k + 1))), by simp [rectPartFn, h1]⟩
      | 2 => exact ⟨(x.val / (k + 1) + x.val % (k + 1)) % k, Nat.mod_lt _ (by omega), by simp [rectPartFn, h1]⟩
    · cases i with | mk v hv =>
      match v with
      | 0 => exact ⟨x.val - k * (k + 1), by dsimp only; omega, by simp [rectPartFn, h1, hlt]⟩
      | 1 => exact ⟨x.val - k * (k + 1), by dsimp only; omega, by simp [rectPartFn, h1, hlt]⟩
      | 2 => exact ⟨(2 * (x.val - k * (k + 1))) % k, Nat.mod_lt _ (by omega), by simp [rectPartFn, h1, hlt]⟩
  part_disj := fun i c1 c2 x _ _ h1 h2 => by
    unfold rectPartFn at h1 h2
    by_cases ha : x.val < k * (k + 1)
    · simp only [ha, ↓reduceIte] at h1 h2
      cases i with | mk v hv =>
      match v with
      | 0 | 1 | 2 =>
        have e1 := of_decide_eq_true h1; have e2 := of_decide_eq_true h2; omega
    · by_cases hb : x.val < k * (k + 1) + s
      · simp only [ha, hb, ↓reduceIte] at h1 h2
        cases i with | mk v hv =>
        match v with
        | 0 | 1 | 2 =>
          have e1 := of_decide_eq_true h1; have e2 := of_decide_eq_true h2; omega
      · simp [ha, hb] at h1
  lowEx := rectLowEx k s hk
  hiEx := rectHiEx k s hk
  lowEx_in_part := fun i c x hc hx => by
    cases i with | mk v hv =>
    match v with
    | 0 =>
      rcases mem_rectExtrasFor.mp hx with ⟨t, ht, hp, hval⟩
      have ht' : t = c := of_decide_eq_true hp
      subst ht'
      simp [rectPartFn, hval, ht]
    | 1 =>
      rcases mem_rectExtrasFor.mp hx with ⟨t, ht, hp, hval⟩
      have ht' : t = c := of_decide_eq_true hp
      subst ht'
      simp [rectPartFn, hval, ht]
    | 2 =>
      cases List.mem_cons.mp hx with
      | inl heq =>
        subst heq
        rcases rectRightCell_props (s := s) hk hc with ⟨hlt, hdiv, hmod⟩
        simp [rectPartFn, hlt, hdiv, hmod, Nat.add_mod_right, Nat.mod_eq_of_lt hc]
      | inr hr =>
        rcases mem_rectExtrasFor.mp hr with ⟨t, ht, hp, hval⟩
        have ht' : (2 * t) % k = c := of_decide_eq_true hp
        simp [rectPartFn, hval, ht', ht]
  hiEx_in_part := fun i c x hc hx => by
    cases i with | mk v hv =>
    match v with
    | 0 =>
      rcases mem_rectExtrasFor.mp hx with ⟨t, ht, hp, hval⟩
      have ht' : t = c := of_decide_eq_true hp
      subst ht'
      simp [rectPartFn, hval, ht]
    | 1 =>
      cases List.mem_cons.mp hx with
      | inl heq =>
        subst heq
        rcases rectRightCell_props (s := s) hk hc with ⟨hlt, hdiv, _⟩
        simp [rectPartFn, hlt, hdiv]
      | inr hr =>
        rcases mem_rectExtrasFor.mp hr with ⟨t, ht, hp, hval⟩
        have ht' : t = c := of_decide_eq_true hp
        subst ht'
        simp [rectPartFn, hval, ht]
    | 2 =>
      rcases mem_rectExtrasFor.mp hx with ⟨t, ht, hp, hval⟩
      have ht' : (2 * t) % k = c := of_decide_eq_true hp
      simp [rectPartFn, hval, ht', ht]
  hiEx_len_le2 := fun i c _ => by
    cases i with | mk v hv =>
    match v with
    | 0 =>
      have := rectExtrasFor_len_le1_of_unique (k := k) (s := s) (pred := sqSinglePred c)
        (fun t1 t2 _ _ h1 h2 => by have := of_decide_eq_true h1; have := of_decide_eq_true h2; omega)
      simp [rectHiEx]; omega
    | 1 =>
      have := rectExtrasFor_len_le1_of_unique (k := k) (s := s) (pred := sqSinglePred c)
        (fun t1 t2 _ _ h1 h2 => by have := of_decide_eq_true h1; have := of_decide_eq_true h2; omega)
      simp [rectHiEx]; omega
    | 2 =>
      exact rectExtrasFor_len_le2_of_at_most_two (k := k) (s := s) (pred := sqDiagPred k c)
        (fun t1 t2 t3 h1 h2 h3 m1 m2 m3 => by
          by_cases e12 : t1 = t2; exact Or.inl e12
          by_cases e13 : t1 = t3; exact Or.inr (Or.inl e13)
          by_cases e23 : t2 = t3; exact Or.inr (Or.inr e23)
          exact False.elim (two_mod_at_most_two k c t1 t2 t3 (by omega) (by omega) (by omega) (by omega)
            (of_decide_eq_true m1) (of_decide_eq_true m2) (of_decide_eq_true m3) e12 e13 e23))
  core_clean := fun i c hc => by
    have cell : ∀ row col, row < k → col < k + 1 →
        ∃ x : Fin (k * (k + 1) + s + 3), x.val < k * (k + 1) ∧ x.val / (k + 1) = row ∧ x.val % (k + 1) = col := by
      intro row col hr' hc'
      have hlt : row * (k + 1) + col < k * (k + 1) := by
        have := Nat.mul_le_mul_right (k + 1) (show row + 1 ≤ k by omega)
        rw [Nat.succ_mul] at this; omega
      exact ⟨⟨row * (k + 1) + col, by omega⟩, hlt,
        by dsimp only; rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hc', Nat.zero_add],
        by dsimp only; rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc']⟩
    have not_ex : ∀ {pred x}, x.val < k * (k + 1) → x ∉ rectExtrasFor k s pred := by
      intro _ x hlt hm; rcases mem_rectExtrasFor.mp hm with ⟨t, _, _, hval⟩; omega
    have not_rc : ∀ {r' x}, r' < k → x.val % (k + 1) < k → x ≠ rectRightCell k s r' hk := by
      intro r' x hr' hmod heq; subst heq
      have := (rectRightCell_props (s := s) hk hr').2.2; omega
    cases i with | mk v hv =>
    match v with
    | 0 =>
      rcases cell 0 c (by omega) hc with ⟨x, hlt, _, hmod⟩
      exact ⟨x, by simp [rectPartFn, hlt, hmod], not_ex hlt, not_ex hlt⟩
    | 1 =>
      rcases cell c 0 hc (by omega) with ⟨x, hlt, hdiv, hmod⟩
      refine ⟨x, by simp [rectPartFn, hlt, hdiv], not_ex hlt, ?_⟩
      intro hm; cases List.mem_cons.mp hm with
      | inl heq => exact not_rc hc (by omega) heq
      | inr hr => exact not_ex hlt hr
    | 2 =>
      dsimp only at hc
      rcases cell 0 c (by omega) (by omega) with ⟨x, hlt, hdiv, hmod⟩
      refine ⟨x, by simp [rectPartFn, hlt, hdiv, hmod, Nat.mod_eq_of_lt hc], ?_, not_ex hlt⟩
      intro hm; cases List.mem_cons.mp hm with
      | inl heq => exact not_rc hc (by omega) heq
      | inr hr => exact not_ex hlt hr
  core_hit := fun i c d hc hd => by
    have cell : ∀ row col, row < k → col < k + 1 →
        ∃ x : Fin (k * (k + 1) + s + 3), x.val < k * (k + 1) ∧ x.val / (k + 1) = row ∧ x.val % (k + 1) = col := by
      intro row col hr' hc'
      have hlt : row * (k + 1) + col < k * (k + 1) := by
        have := Nat.mul_le_mul_right (k + 1) (show row + 1 ≤ k by omega)
        rw [Nat.succ_mul] at this; omega
      exact ⟨⟨row * (k + 1) + col, by omega⟩, hlt,
        by dsimp only; rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hc', Nat.zero_add],
        by dsimp only; rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc']⟩
    have not_ex : ∀ {pred x}, x.val < k * (k + 1) → x ∉ rectExtrasFor k s pred := by
      intro _ x hlt hm; rcases mem_rectExtrasFor.mp hm with ⟨t, _, _, hval⟩; omega
    have not_rc : ∀ {r' x}, r' < k → x.val % (k + 1) < k → x ≠ rectRightCell k s r' hk := by
      intro r' x hr' hmod heq; subst heq
      have := (rectRightCell_props (s := s) hk hr').2.2; omega
    cases i with | mk v hv =>
    match v with
    | 0 =>
      have hd' : d < k := hd
      let row := (d + k - c % k) % k
      have hrow : row < k := Nat.mod_lt _ (by omega)
      rcases cell row c hrow hc with ⟨x, hlt, hdiv, hmod⟩
      have hsum : (row + c) % k = d := by
        have hcm : c % k < k := Nat.mod_lt _ (by omega)
        have h1 : (row + c) % k = (d + k - c % k + c % k) % k := by
          rw [Nat.add_mod row c k, Nat.mod_mod, Nat.add_mod (d + k - c % k) (c % k) k, Nat.mod_mod]
        rw [h1, show d + k - c % k + c % k = d + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hd']
      exact ⟨x, by simp [rectPartFn, hlt, hmod], not_ex hlt,
             by simp [cycPrev, rectPartFn, hlt, hdiv, hmod, hsum], not_ex hlt⟩
    | 1 =>
      rcases cell c d hc hd with ⟨x, hlt, hdiv, hmod⟩
      exact ⟨x, by simp [rectPartFn, hlt, hdiv], not_ex hlt,
             by simp [cycPrev, rectPartFn, hlt, hmod], not_ex hlt⟩
    | 2 =>
      have hc' : c < k := hc
      have hd' : d < k := hd
      let col := (c + k - d) % k
      have hcol : col < k := Nat.mod_lt _ (by omega)
      rcases cell d col hd' (Nat.lt_succ_of_lt hcol) with ⟨x, hlt, hdiv, hmod⟩
      have hsum : (d + col) % k = c := by
        have h1 : (d + col) % k = (d + (c + k - d)) % k := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [h1, show d + (c + k - d) = c + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hc']
      refine ⟨x, by simp [rectPartFn, hlt, hdiv, hmod, hsum], ?_,
              by simp [cycPrev, rectPartFn, hlt, hdiv], ?_⟩
      · intro hm; cases List.mem_cons.mp hm with
        | inl heq => exact not_rc hc' (by rw [hmod]; exact hcol) heq
        | inr hr => exact not_ex hlt hr
      · intro hm; cases List.mem_cons.mp hm with
        | inl heq => exact not_rc hd' (by rw [hmod]; exact hcol) heq
        | inr hr => exact not_ex hlt hr
  low_cover := fun i c d x y hc hd hxc hyc hxd hyd hne => by
    have ex_in : ∀ (z : Fin (k * (k + 1) + s + 3)), k * (k + 1) ≤ z.val →
        rectPartFn k s i c z = true → z ∈ rectLowEx k s hk i c := by
      intro z hzex hzc
      have hzlt : z.val < k * (k + 1) + s := by
        unfold rectPartFn at hzc; by_cases h : z.val < k * (k + 1) + s; exact h
        simp [show ¬ z.val < k * (k + 1) by omega, h] at hzc
      unfold rectPartFn at hzc; simp only [show ¬ z.val < k * (k + 1) by omega, hzlt, ↓reduceIte] at hzc
      cases i with | mk v hv =>
      match v with
      | 0 => exact mem_rectExtrasFor.mpr ⟨z.val - k * (k + 1), by omega, hzc, by omega⟩
      | 1 => exact mem_rectExtrasFor.mpr ⟨z.val - k * (k + 1), by omega, hzc, by omega⟩
      | 2 => exact List.mem_cons_of_mem _ (mem_rectExtrasFor.mpr ⟨z.val - k * (k + 1), by omega, hzc, by omega⟩)
    by_cases hxex : k * (k + 1) ≤ x.val
    · exact Or.inl (ex_in x hxex hxc)
    · by_cases hyex : k * (k + 1) ≤ y.val
      · exact Or.inr (ex_in y hyex hyc)
      · have hxlt : x.val < k * (k + 1) := by omega
        have hylt : y.val < k * (k + 1) := by omega
        have hxa := Nat.div_add_mod x.val (k + 1)
        have hya := Nat.div_add_mod y.val (k + 1)
        unfold rectPartFn at hxc hyc hxd hyd
        simp only [hxlt, hylt, ↓reduceIte] at hxc hyc hxd hyd
        cases i with | mk v hv =>
        match v with
        | 0 =>
          exfalso; apply hne; apply Fin.ext
          have e1 := of_decide_eq_true hxc; have e2 := of_decide_eq_true hyc
          have e3 := of_decide_eq_true hxd; have e4 := of_decide_eq_true hyd
          have hr_eq := mod_cancel_k k (x.val / (k + 1)) (y.val / (k + 1)) c (by omega)
            (Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hxlt (Nat.mul_comm k (k + 1))))
            (Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hylt (Nat.mul_comm k (k + 1))))
            (by rw [← e1, e3, ← e4, e2]; rw [e1])
          rw [← hxa, ← hya, hr_eq, e1, e2]
        | 1 =>
          exfalso; apply hne; apply Fin.ext
          have e1 := of_decide_eq_true hxc; have e2 := of_decide_eq_true hyc
          have e3 := of_decide_eq_true hxd; have e4 := of_decide_eq_true hyd
          rw [← hxa, ← hya, e1, e2, e3, e4]
        | 2 =>
          have hd' : d < k := hd
          have e1 := of_decide_eq_true hxc; have e2 := of_decide_eq_true hyc
          have e3 := of_decide_eq_true hxd; have e4 := of_decide_eq_true hyd
          by_cases hxrk : x.val % (k + 1) = k
          · left
            have hdeq : d = c := by rw [← e1, e3, hxrk, Nat.add_mod_right, Nat.mod_eq_of_lt hd']
            subst hdeq
            apply List.mem_cons.mpr; left; apply Fin.ext
            rw [rectRightCell, dite_eq_left hd']
            dsimp only
            rw [← hxa, e3, hxrk, Nat.mul_comm]
          · by_cases hyrk : y.val % (k + 1) = k
            · right
              have hdeq : d = c := by rw [← e2, e4, hyrk, Nat.add_mod_right, Nat.mod_eq_of_lt hd']
              subst hdeq
              apply List.mem_cons.mpr; left; apply Fin.ext
              rw [rectRightCell, dite_eq_left hd']
              dsimp only
              rw [← hya, e4, hyrk, Nat.mul_comm]
            · exfalso; apply hne; apply Fin.ext
              have hcx : x.val % (k + 1) < k := by have := Nat.mod_lt x.val (show 0 < k + 1 by omega); omega
              have hcy : y.val % (k + 1) < k := by have := Nat.mod_lt y.val (show 0 < k + 1 by omega); omega
              have hc_eq := mod_cancel_k k (x.val % (k + 1)) (y.val % (k + 1)) d (by omega) hcx hcy
                (by rw [Nat.add_comm _ d, Nat.add_comm _ d, ← e3, e1, ← e2, e4]; rw [e3])
              rw [← hxa, ← hya, e3, e4, hc_eq]
  hi_sat := fun i c B hc _ hBsub _ => by
    cases i with | mk v hv =>
    match v with
    | 0 =>
      by_cases hAllEx : ∀ x, B x = true → k * (k + 1) ≤ x.val
      · left; intro x hBx
        have hxc := hBsub x hBx; have hxex := hAllEx x hBx
        have hxlt : x.val < k * (k + 1) + s := by
          unfold rectPartFn at hxc; by_cases h : x.val < k * (k + 1) + s; exact h
          simp [show ¬ x.val < k * (k + 1) by omega, h] at hxc
        unfold rectPartFn at hxc; simp only [show ¬ x.val < k * (k + 1) by omega, hxlt, ↓reduceIte] at hxc
        exact mem_rectExtrasFor.mpr ⟨x.val - k * (k + 1), by omega, hxc, by omega⟩
      · right
        have hex : ∃ x, B x = true ∧ x.val < k * (k + 1) := by
          apply Classical.byContradiction; intro hno; apply hAllEx; intro x hBx
          by_cases h : k * (k + 1) ≤ x.val; exact h; exact absurd ⟨x, hBx, by omega⟩ hno
        rcases hex with ⟨x0, hBx0, hx0lt⟩
        let d0 := x0.val / (k + 1)
        have hd0 : d0 < k := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hx0lt (Nat.mul_comm k (k + 1)))
        refine ⟨d0, hd0, (rectLowEx k s hk (cycNext ⟨0, hv⟩) d0).length, Nat.le_refl _, fun z hzd hznl hzc => ?_⟩
        rw [take_len_eq] at hznl
        have hzlt : z.val < k * (k + 1) := by
          by_cases h : z.val < k * (k + 1); exact h
          exfalso; apply hznl
          have hzlt' : z.val < k * (k + 1) + s := by
            unfold rectPartFn at hzd; by_cases h' : z.val < k * (k + 1) + s; exact h'
            simp [h, h'] at hzd
          unfold rectPartFn at hzd; simp only [h, hzlt', ↓reduceIte] at hzd
          exact mem_rectExtrasFor.mpr ⟨z.val - k * (k + 1), by omega, hzd, by omega⟩
        have hzeq : z = x0 := by
          apply Fin.ext
          have hx0c := hBsub x0 hBx0
          unfold rectPartFn at hzc hzd hx0c
          simp only [hzlt, hx0lt, ↓reduceIte] at hzc hzd hx0c
          have e1 := of_decide_eq_true hzc; have e2 := of_decide_eq_true hx0c; have e3 := of_decide_eq_true hzd
          have hza := Nat.div_add_mod z.val (k + 1); have hxa := Nat.div_add_mod x0.val (k + 1)
          rw [← hza, ← hxa, e3, e1, e2]
        rw [hzeq]; exact hBx0
    | 2 =>
      by_cases hAllEx : ∀ x, B x = true → k * (k + 1) ≤ x.val
      · left; intro x hBx
        have hxc := hBsub x hBx; have hxex := hAllEx x hBx
        have hxlt : x.val < k * (k + 1) + s := by
          unfold rectPartFn at hxc; by_cases h : x.val < k * (k + 1) + s; exact h
          simp [show ¬ x.val < k * (k + 1) by omega, h] at hxc
        unfold rectPartFn at hxc; simp only [show ¬ x.val < k * (k + 1) by omega, hxlt, ↓reduceIte] at hxc
        exact mem_rectExtrasFor.mpr ⟨x.val - k * (k + 1), by omega, hxc, by omega⟩
      · right
        have hex : ∃ x, B x = true ∧ x.val < k * (k + 1) := by
          apply Classical.byContradiction; intro hno; apply hAllEx; intro x hBx
          by_cases h : k * (k + 1) ≤ x.val; exact h; exact absurd ⟨x, hBx, by omega⟩ hno
        rcases hex with ⟨x0, hBx0, hx0lt⟩
        let d0 := x0.val % (k + 1)
        have hd0 : d0 < k + 1 := Nat.mod_lt _ (by omega)
        refine ⟨d0, hd0, (rectLowEx k s hk (cycNext ⟨2, hv⟩) d0).length, Nat.le_refl _, fun z hzd hznl hzc => ?_⟩
        rw [take_len_eq] at hznl
        have hzlt : z.val < k * (k + 1) := by
          by_cases h : z.val < k * (k + 1); exact h
          exfalso; apply hznl
          have hzlt' : z.val < k * (k + 1) + s := by
            unfold rectPartFn at hzd; by_cases h' : z.val < k * (k + 1) + s; exact h'
            simp [h, h'] at hzd
          unfold rectPartFn at hzd; simp only [h, hzlt', ↓reduceIte] at hzd
          exact mem_rectExtrasFor.mpr ⟨z.val - k * (k + 1), by omega, hzd, by omega⟩
        have hzeq : z = x0 := by
          apply Fin.ext
          have hx0c := hBsub x0 hBx0
          unfold rectPartFn at hzc hzd hx0c
          simp only [hzlt, hx0lt, ↓reduceIte] at hzc hzd hx0c
          have e1 := of_decide_eq_true hzc; have e2 := of_decide_eq_true hx0c; have e3 := of_decide_eq_true hzd
          have hr_eq := mod_cancel_k k (z.val / (k + 1)) (x0.val / (k + 1)) d0 (by omega)
            (Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hzlt (Nat.mul_comm k (k + 1))))
            (Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hx0lt (Nat.mul_comm k (k + 1))))
            (by rw [← e3, e1, ← e2]; rw [e3])
          have hza := Nat.div_add_mod z.val (k + 1); have hxa := Nat.div_add_mod x0.val (k + 1)
          rw [← hza, ← hxa, hr_eq, e3]
        rw [hzeq]; exact hBx0
    | 1 =>
      by_cases hAllHi : ∀ x, B x = true → x ∈ rectHiEx k s hk 1 c
      · exact Or.inl hAllHi
      · right
        have hex : ∃ x, B x = true ∧ x ∉ rectHiEx k s hk 1 c := by
          apply Classical.byContradiction; intro hno; apply hAllHi; intro x hBx
          by_cases hm : x ∈ rectHiEx k s hk 1 c; exact hm; exact absurd ⟨x, hBx, hm⟩ hno
        rcases hex with ⟨x0, hBx0, hx0nhi⟩
        have hx0c := hBsub x0 hBx0
        have hx0lt : x0.val < k * (k + 1) := by
          by_cases h : x0.val < k * (k + 1); exact h
          exfalso; apply hx0nhi
          have hlt' : x0.val < k * (k + 1) + s := by
            unfold rectPartFn at hx0c; by_cases h' : x0.val < k * (k + 1) + s; exact h'
            simp [h, h'] at hx0c
          unfold rectPartFn at hx0c; simp only [h, hlt', ↓reduceIte] at hx0c
          exact List.mem_cons_of_mem _ (mem_rectExtrasFor.mpr ⟨x0.val - k * (k + 1), by omega, hx0c, by omega⟩)
        have hx0_col_lt_k : x0.val % (k + 1) < k := by
          have hm := Nat.mod_lt x0.val (show 0 < k + 1 by omega)
          by_cases h : x0.val % (k + 1) = k
          · exfalso; apply hx0nhi
            apply List.mem_cons.mpr; left; apply Fin.ext
            unfold rectPartFn at hx0c; simp only [hx0lt, ↓reduceIte] at hx0c
            have hxa := Nat.div_add_mod x0.val (k + 1)
            simp only [rectRightCell, hc, ↓reduceDIte]
            rw [← hxa, of_decide_eq_true hx0c, h, Nat.mul_comm]
          · omega
        have hx0_row : x0.val / (k + 1) = c := by
          unfold rectPartFn at hx0c; simp only [hx0lt, ↓reduceIte] at hx0c; exact of_decide_eq_true hx0c
        let d0 := (c + x0.val % (k + 1)) % k
        have hd0 : d0 < k := Nat.mod_lt _ (by omega)
        have hgrid_eq : ∀ z, z.val < k * (k + 1) → z ≠ rectRightCell k s d0 hk →
            rectPartFn k s 2 d0 z = true → rectPartFn k s 1 c z = true → z = x0 := by
          intro z hzlt hznrc hzd hzc
          apply Fin.ext
          unfold rectPartFn at hzd hzc; simp only [hzlt, ↓reduceIte] at hzd hzc
          have hzr := of_decide_eq_true hzc
          have hzd' := of_decide_eq_true hzd
          have hz_col_lt_k : z.val % (k + 1) < k := by
            have hm := Nat.mod_lt z.val (show 0 < k + 1 by omega)
            by_cases h : z.val % (k + 1) = k
            · exfalso; apply hznrc; apply Fin.ext
              have hcd : c = d0 := by rw [← hzd', hzr, h, Nat.add_mod_right, Nat.mod_eq_of_lt hc]
              have hza := Nat.div_add_mod z.val (k + 1)
              simp only [rectRightCell, hd0, ↓reduceDIte]
              rw [← hza, hzr, hcd, h, Nat.mul_comm]
            · omega
          have hc_eq := mod_cancel_k k (z.val % (k + 1)) (x0.val % (k + 1)) c (by omega) hz_col_lt_k hx0_col_lt_k
            (by rw [Nat.add_comm (z.val % (k + 1)) c, Nat.add_comm (x0.val % (k + 1)) c, ← hzr, hzd', hzr])
          have hza := Nat.div_add_mod z.val (k + 1); have hxa := Nat.div_add_mod x0.val (k + 1)
          rw [← hza, ← hxa, hzr, hx0_row, hc_eq]
        by_cases hBex : ∃ e, e ∈ rectExtrasFor k s (sqDiagPred k d0) ∧ rectPartFn k s 1 c e = true ∧ B e = true
        · refine ⟨d0, hd0, 1, by simp [cycNext, rectLowEx], fun z hzd hznl hzc => ?_⟩
          have hznrc : z ≠ rectRightCell k s d0 hk := fun heq => hznl (by simp [cycNext, rectLowEx, heq])
          by_cases hzlt : z.val < k * (k + 1)
          · rw [hgrid_eq z hzlt hznrc hzd hzc]; exact hBx0
          · rcases hBex with ⟨e, he_mem, hec, hBe⟩
            have hze : z = e := by
              have hzlt' : z.val < k * (k + 1) + s := by
                unfold rectPartFn at hzc; by_cases h' : z.val < k * (k + 1) + s; exact h'
                simp [hzlt, h'] at hzc
              unfold rectPartFn at hzc; simp only [hzlt, hzlt', ↓reduceIte] at hzc
              rcases mem_rectExtrasFor.mp he_mem with ⟨te, _, _, heval⟩
              unfold rectPartFn at hec
              simp only [heval, show ¬ (k * (k + 1) + te < k * (k + 1)) by omega,
                         show k * (k + 1) + te < k * (k + 1) + s by omega, ↓reduceIte] at hec
              apply Fin.ext; rw [heval]
              have := of_decide_eq_true hzc; have := of_decide_eq_true hec; omega
            rw [hze]; exact hBe
        · refine ⟨d0, hd0, (rectLowEx k s hk (cycNext ⟨1, hv⟩) d0).length, Nat.le_refl _, fun z hzd hznl hzc => ?_⟩
          rw [take_len_eq] at hznl
          have hznrc : z ≠ rectRightCell k s d0 hk := fun heq => hznl (by simp [cycNext, rectLowEx, heq])
          have hzlt : z.val < k * (k + 1) := by
            by_cases h : z.val < k * (k + 1); exact h
            exfalso; apply hznl
            have hzlt' : z.val < k * (k + 1) + s := by
              unfold rectPartFn at hzd; by_cases h' : z.val < k * (k + 1) + s; exact h'
              simp [h, h'] at hzd
            unfold rectPartFn at hzd; simp only [h, hzlt', ↓reduceIte] at hzd
            exact List.mem_cons_of_mem _ (mem_rectExtrasFor.mpr ⟨z.val - k * (k + 1), by omega, hzd, by omega⟩)
          rw [hgrid_eq z hzlt hznrc hzd hzc]; exact hBx0

/-- Size bound for `rectPart k s` (`n = k*(k+1) + s + 3`, `0 <= s <= k`). -/
theorem rectPart_length_le (k s : Nat) (hk : 3 ≤ k) (hs : s ≤ k) :
    let F := (rectPart k s hk hs).family
    F.length ≤ 15 * k + 10 + (if k % 2 = 0 then k / 2 else 0) ∧
    (k % 2 = 1 → F.length ≤ 15 * k + 10) ∧
    (s = 0 → F.length ≤ 8 * k + 10) := by
  have hsingle_len : ∀ c, c < k + 1 → (rectExtrasFor k s (sqSinglePred c)).length = if c < s then 1 else 0 := by
    intro c _
    by_cases hcs : c < s
    · simp only [hcs, ↓reduceIte]
      have hle := rectExtrasFor_len_le1_of_unique (k := k) (s := s) (pred := sqSinglePred c)
        (fun t1 t2 _ _ h1 h2 => by have := of_decide_eq_true h1; have := of_decide_eq_true h2; omega)
      have hne : rectExtrasFor k s (sqSinglePred c) ≠ [] := by
        intro he
        have hm : (⟨k * (k + 1) + c, by omega⟩ : Fin (k * (k + 1) + s + 3)) ∈ rectExtrasFor k s (sqSinglePred c) :=
          mem_rectExtrasFor.mpr ⟨c, hcs, by simp [sqSinglePred], rfl⟩
        rw [he] at hm; cases hm
      cases hl : (rectExtrasFor k s (sqSinglePred c)).length
      · exact absurd (List.eq_nil_of_length_eq_zero hl) hne
      · omega
    · simp only [hcs, ↓reduceIte]
      exact rectExtrasFor_len_eq0 (fun t ht => by simp [sqSinglePred]; omega)
  have h0_sum : ((List.range (k + 1)).map (fun c =>
      (rectLowEx k s hk 0 c).length + 1 + 2 ^ (rectHiEx k s hk 0 c).length)).sum = 2 * k + 2 + 2 * s := by
    have hpt : ∀ c, c < k + 1 → (rectLowEx k s hk 0 c).length + 1 + 2 ^ (rectHiEx k s hk 0 c).length =
        2 + 2 * (if c < s then 1 else 0) := by
      intro c hc; simp only [rectLowEx, rectHiEx, hsingle_len c hc]; split <;> decide
    have heq : ((List.range (k + 1)).map (fun c =>
        (rectLowEx k s hk 0 c).length + 1 + 2 ^ (rectHiEx k s hk 0 c).length)).sum =
        ((List.range (k + 1)).map (fun c => 2 + 2 * (if c < s then 1 else 0))).sum :=
      Nat.le_antisymm (sum_range_le_sum _ _ _ (fun c hc => by rw [hpt c hc]; exact Nat.le_refl _))
        (sum_range_le_sum _ _ _ (fun c hc => by rw [hpt c hc]; exact Nat.le_refl _))
    rw [heq, sum_range_add, sum_range_eq_const (k + 1) 2 _ (fun _ _ => rfl)]
    have h2if : ((List.range (k + 1)).map (fun c => 2 * (if c < s then 1 else 0))).sum = 2 * s := by
      have : ∀ m, ((List.range m).map (fun c => 2 * (if c < s then 1 else 0))).sum = 2 * min m s := by
        intro m; induction m with
        | zero => simp
        | succ m' ih =>
          rw [List.range_succ, List.map_append, List.sum_append]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, ih]
          split <;> omega
      rw [this, Nat.min_eq_right (by omega)]
    rw [h2if]; omega
  have h1_sum : ((List.range k).map (fun c =>
      (rectLowEx k s hk 1 c).length + 1 + 2 ^ (rectHiEx k s hk 1 c).length)).sum = 3 * k + 3 * s := by
    have hpt : ∀ c, c < k → (rectLowEx k s hk 1 c).length + 1 + 2 ^ (rectHiEx k s hk 1 c).length =
        3 + 3 * (if c < s then 1 else 0) := by
      intro c hc; simp only [rectLowEx, rectHiEx, List.length_cons, hsingle_len c (by omega)]; split <;> decide
    have heq : ((List.range k).map (fun c =>
        (rectLowEx k s hk 1 c).length + 1 + 2 ^ (rectHiEx k s hk 1 c).length)).sum =
        ((List.range k).map (fun c => 3 + 3 * (if c < s then 1 else 0))).sum :=
      Nat.le_antisymm (sum_range_le_sum _ _ _ (fun c hc => by rw [hpt c hc]; exact Nat.le_refl _))
        (sum_range_le_sum _ _ _ (fun c hc => by rw [hpt c hc]; exact Nat.le_refl _))
    rw [heq, sum_range_add, sum_range_eq_const k 3 _ (fun _ _ => rfl)]
    have h3if : ((List.range k).map (fun c => 3 * (if c < s then 1 else 0))).sum = 3 * s := by
      have : ∀ m, ((List.range m).map (fun c => 3 * (if c < s then 1 else 0))).sum = 3 * min m s := by
        intro m; induction m with
        | zero => simp
        | succ m' ih =>
          rw [List.range_succ, List.map_append, List.sum_append]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, ih]
          split <;> omega
      rw [this, Nat.min_eq_right hs]
    rw [h3if]; omega
  have hdiag_sum_m : ((List.range k).map (fun d => (rectExtrasFor k s (sqDiagPred k d)).length)).sum = s := by
    have h_eq : ∀ (xs : List Nat), (∀ t ∈ xs, t < s) →
        ((List.range k).map (fun d => (xs.filter (sqDiagPred k d)).length)).sum = xs.length := by
      intro xs hxs
      induction xs with
      | nil => simp only [List.filter_nil, List.length_nil]; rw [sum_range_eq_const k 0 _ (fun _ _ => rfl)]; simp
      | cons a rest ih =>
        have hstep : ∀ d, ((a :: rest).filter (sqDiagPred k d)).length =
            (if (2 * a) % k = d then 1 else 0) + (rest.filter (sqDiagPred k d)).length := by
          intro d; simp only [List.filter, sqDiagPred]; split <;> split <;> simp_all [Nat.add_comm]
        have heq_s : ((List.range k).map (fun d => ((a :: rest).filter (sqDiagPred k d)).length)).sum =
            ((List.range k).map (fun d => (if (2 * a) % k = d then 1 else 0) + (rest.filter (sqDiagPred k d)).length)).sum :=
          Nat.le_antisymm (sum_range_le_sum _ _ _ (fun d _ => by rw [hstep d]; exact Nat.le_refl _))
            (sum_range_le_sum _ _ _ (fun d _ => by rw [hstep d]; exact Nat.le_refl _))
        rw [heq_s, sum_range_add, ih (fun t ht => hxs t (List.mem_cons_of_mem a ht))]
        have h1hit : ∀ m v, ((List.range m).map (fun d => if v = d then 1 else 0)).sum = if v < m then 1 else 0 := by
          intro m v; induction m with
          | zero => simp
          | succ m' ihm =>
            rw [List.range_succ, List.map_append, List.sum_append]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, ihm]
            by_cases h1 : v < m'
            · simp [h1, show v ≠ m' by omega, show v < m' + 1 by omega]
            · by_cases h2 : v = m'
              · simp [h2, show m' < m' + 1 by omega]
              · simp [h1, h2, show ¬ (v < m' + 1) by omega]
        rw [h1hit k ((2 * a) % k), ite_eq_left (Nat.mod_lt _ (by omega))]; simp; omega
    have hmap : ∀ d, (rectExtrasFor k s (sqDiagPred k d)).length = ((List.range s).filter (sqDiagPred k d)).length := by
      intro d; unfold rectExtrasFor; rw [List.length_map]
    have := h_eq (List.range s) (fun t ht => List.mem_range.mp ht)
    rw [List.length_range] at this
    calc ((List.range k).map (fun d => (rectExtrasFor k s (sqDiagPred k d)).length)).sum
        = ((List.range k).map (fun d => ((List.range s).filter (sqDiagPred k d)).length)).sum :=
          Nat.le_antisymm (sum_range_le_sum _ _ _ (fun d _ => by rw [hmap d]; exact Nat.le_refl _))
            (sum_range_le_sum _ _ _ (fun d _ => by rw [hmap d]; exact Nat.le_refl _))
      _ = s := this
  have hdiag_len_le : ∀ d, (rectExtrasFor k s (sqDiagPred k d)).length ≤ if k % 2 = 0 then 2 else 1 := by
    intro d
    by_cases hev : k % 2 = 0
    · simp only [hev, ↓reduceIte]
      exact rectExtrasFor_len_le2_of_at_most_two (k := k) (s := s) (pred := sqDiagPred k d)
        (fun t1 t2 t3 h1 h2 h3 m1 m2 m3 => by
          by_cases e12 : t1 = t2; exact Or.inl e12
          by_cases e13 : t1 = t3; exact Or.inr (Or.inl e13)
          by_cases e23 : t2 = t3; exact Or.inr (Or.inr e23)
          exact False.elim (two_mod_at_most_two k d t1 t2 t3 (by omega) (by omega) (by omega) (by omega)
            (of_decide_eq_true m1) (of_decide_eq_true m2) (of_decide_eq_true m3) e12 e13 e23))
    · simp only [hev, ↓reduceIte]
      exact rectExtrasFor_len_le1_of_unique (k := k) (s := s) (pred := sqDiagPred k d)
        (fun t1 t2 h1 h2 m1 m2 => two_mod_odd_inj k t1 t2 (by omega) (by omega) (by omega)
          (by rw [of_decide_eq_true m1, of_decide_eq_true m2]))
  have hdiag_odd_d : ∀ d, k % 2 = 0 → d % 2 = 1 → (rectExtrasFor k s (sqDiagPred k d)).length = 0 := by
    intro d hev hodd
    exact rectExtrasFor_len_eq0 (fun t _ => by
      simp only [sqDiagPred, decide_eq_false_iff_not]
      intro hm
      have hdm := Nat.div_add_mod (2 * t) k
      have hk2 : k = 2 * (k / 2) := by omega
      have : k * (2 * t / k) = 2 * (k / 2 * (2 * t / k)) := by
        rw [← Nat.mul_assoc, ← hk2]
      omega)
  have hcount_even_le : ∀ m, ((List.range m).map (fun d => if d % 2 = 0 then 1 else 0)).sum = (m + 1) / 2 := by
    intro m; induction m with
    | zero => simp
    | succ m' ih =>
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, ih]
      split <;> omega
  have hmul2 : ∀ m (f : Nat → Nat), ((List.range m).map (fun d => 2 * f d)).sum =
      2 * ((List.range m).map f).sum := by
    intro m f; induction m with
    | zero => simp
    | succ m' ih =>
      rw [List.range_succ, List.map_append, List.sum_append,
          List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, ih]; omega
  have h2_sum_le : ((List.range k).map (fun d =>
      (rectLowEx k s hk 2 d).length + 1 + 2 ^ (rectHiEx k s hk 2 d).length)).sum ≤
      3 * k + 2 * s + (if k % 2 = 0 then k / 2 else 0) := by
    by_cases hev : k % 2 = 0
    · simp only [hev, ↓reduceIte]
      have hpt : ∀ d, d < k →
          (rectLowEx k s hk 2 d).length + 1 + 2 ^ (rectHiEx k s hk 2 d).length ≤
          (3 + (if d % 2 = 0 then 1 else 0)) + 2 * (rectExtrasFor k s (sqDiagPred k d)).length := by
        intro d _
        simp only [rectLowEx, rectHiEx, List.length_cons]
        by_cases hdp : d % 2 = 0
        · simp only [hdp, ↓reduceIte]
          have hl := hdiag_len_le d; simp [hev] at hl
          match (rectExtrasFor k s (sqDiagPred k d)).length, hl with | 0, _ | 1, _ | 2, _ => decide
        · simp only [hdp, ↓reduceIte]
          have h0 := hdiag_odd_d d hev (by omega); simp [h0]
      calc _ ≤ ((List.range k).map (fun d =>
               (3 + (if d % 2 = 0 then 1 else 0)) + 2 * (rectExtrasFor k s (sqDiagPred k d)).length)).sum :=
             sum_range_le_sum k _ _ hpt
        _ = ((List.range k).map (fun d => 3 + (if d % 2 = 0 then 1 else 0))).sum +
            ((List.range k).map (fun d => 2 * (rectExtrasFor k s (sqDiagPred k d)).length)).sum :=
             sum_range_add k _ _
        _ = 3 * k + (k + 1) / 2 + 2 * s := by
             rw [sum_range_add, sum_range_eq_const k 3 _ (fun _ _ => rfl), hcount_even_le k, hmul2, hdiag_sum_m]; omega
        _ = 3 * k + 2 * s + k / 2 := by omega
    · simp only [hev, ↓reduceIte]
      have hpt : ∀ d, d < k →
          (rectLowEx k s hk 2 d).length + 1 + 2 ^ (rectHiEx k s hk 2 d).length ≤
          3 + 2 * (rectExtrasFor k s (sqDiagPred k d)).length := by
        intro d _
        simp only [rectLowEx, rectHiEx, List.length_cons]
        have hl := hdiag_len_le d; simp [hev] at hl
        match (rectExtrasFor k s (sqDiagPred k d)).length, hl with | 0, _ | 1, _ => decide
      calc _ ≤ ((List.range k).map (fun d => 3 + 2 * (rectExtrasFor k s (sqDiagPred k d)).length)).sum :=
             sum_range_le_sum k _ _ hpt
        _ = 3 * k + 2 * s := by
             rw [sum_range_add, sum_range_eq_const k 3 _ (fun _ _ => rfl), hmul2, hdiag_sum_m]; omega
        _ = 3 * k + 2 * s + 0 := by omega
  have hF_le : (rectPart k s hk hs).family.length ≤
      8 * k + 10 + 7 * s + (if k % 2 = 0 then k / 2 else 0) := by
    simp only [ThreePart.length_family, ThreePart.length_FiList]
    change 2 + (2 + ((List.range (k + 1)).map (fun c => (rectLowEx k s hk 0 c).length + 1 + 2 ^ (rectHiEx k s hk 0 c).length)).sum) +
           (2 + ((List.range k).map (fun c => (rectLowEx k s hk 1 c).length + 1 + 2 ^ (rectHiEx k s hk 1 c).length)).sum) +
           (2 + ((List.range k).map (fun c => (rectLowEx k s hk 2 c).length + 1 + 2 ^ (rectHiEx k s hk 2 c).length)).sum) ≤ _
    rw [h0_sum, h1_sum]; omega
  refine ⟨by omega, fun hodd => by
    have : ¬ (k % 2 = 0) := by omega
    simp only [this, ↓reduceIte] at hF_le; omega, fun hs0 => ?_⟩
  subst hs0
  have h2_zero : ((List.range k).map (fun d =>
      (rectLowEx k 0 hk 2 d).length + 1 + 2 ^ (rectHiEx k 0 hk 2 d).length)).sum = 3 * k := by
    have hz : ∀ d, d < k → (rectLowEx k 0 hk 2 d).length + 1 + 2 ^ (rectHiEx k 0 hk 2 d).length = 3 := by
      intro d _
      have := rectExtrasFor_len_eq0 (k := k) (s := 0) (pred := sqDiagPred k d) (fun _ ht => by omega)
      simp [rectLowEx, rectHiEx, this]
    rw [sum_range_eq_const k 3 _ hz, Nat.mul_comm]
  simp only [ThreePart.length_family, ThreePart.length_FiList]
  change 2 + (2 + ((List.range (k + 1)).map (fun c => (rectLowEx k 0 hk 0 c).length + 1 + 2 ^ (rectHiEx k 0 hk 0 c).length)).sum) +
         (2 + ((List.range k).map (fun c => (rectLowEx k 0 hk 1 c).length + 1 + 2 ^ (rectHiEx k 0 hk 1 c).length)).sum) +
         (2 + ((List.range k).map (fun c => (rectLowEx k 0 hk 2 c).length + 1 + 2 ^ (rectHiEx k 0 hk 2 c).length)).sum) ≤ _
  rw [h0_sum, h1_sum, h2_zero]; omega

/-! ## Section 6: Main Theorem (all n >= 12) -/

def transportFamily {m n : Nat} (h : m = n) (F : List (Fin m → Bool)) : List (Fin n → Bool) :=
  h ▸ F

theorem transport_spec {m n : Nat} (h : m = n) (F : List (Fin m → Bool))
    (hsat : isNPlusSaturated F) :
    isNPlusSaturated (transportFamily h F) ∧ (transportFamily h F).length = F.length := by
  subst h; exact ⟨hsat, rfl⟩

theorem nplus_sat_upper (n : Nat) (hn : 12 ≤ n) :
    ∃ F : List (Fin n → Bool),
      isNPlusFree F ∧
      isNPlusSaturated F ∧
      2 * F.length ≤ 31 * Nat.sqrt (n - 3) + 20 ∧
      (Nat.sqrt (n - 3) % 2 = 1 → F.length ≤ 15 * Nat.sqrt (n - 3) + 10) ∧
      (n - 3 = Nat.sqrt (n - 3) * Nat.sqrt (n - 3) → F.length ≤ 6 * Nat.sqrt (n - 3) + 8) ∧
      (n - 3 = Nat.sqrt (n - 3) * (Nat.sqrt (n - 3) + 1) → F.length ≤ 8 * Nat.sqrt (n - 3) + 10) := by
  let m := n - 3
  let k := Nat.sqrt m
  have hk_sq : k * k ≤ m := Nat.sqrt_le m
  have hlt_sq : m < (k + 1) * (k + 1) := Nat.lt_succ_sqrt m
  have hk3 : 3 ≤ k := by
    by_cases h : 3 ≤ k; exact h
    have hle3 : k + 1 ≤ 3 := by omega
    have : (k + 1) * (k + 1) ≤ 3 * 3 := Nat.mul_le_mul hle3 hle3
    omega
  by_cases hmid : m < k * (k + 1)
  · let r := m - k * k
    have hr : r < k := by
      have : k * (k + 1) = k * k + k := Nat.mul_succ k k
      omega
    have heq : k * k + r + 3 = n := by omega
    let T := sqPart k r hk3 hr
    have hsat := T.family_nplus_saturated
    have hlen := sqPart_length_le k r hk3 hr
    rcases transport_spec heq T.family hsat with ⟨hsat', hlen'⟩
    refine ⟨transportFamily heq T.family, hsat'.1, hsat', ?_, ?_, ?_, ?_⟩
    · change 2 * (transportFamily heq T.family).length ≤ 31 * k + 20
      rw [hlen']; dsimp only [T]; have h1 := hlen.1; split at h1 <;> omega
    · change k % 2 = 1 → (transportFamily heq T.family).length ≤ 15 * k + 10
      intro hodd; rw [hlen']; exact hlen.2.1 hodd
    · change m = k * k → (transportFamily heq T.family).length ≤ 6 * k + 8
      intro hm; rw [hlen']; exact hlen.2.2 (by omega)
    · change m = k * (k + 1) → (transportFamily heq T.family).length ≤ 8 * k + 10
      intro hm; omega
  · let s := m - k * (k + 1)
    have hs : s ≤ k := by
      have h1 : (k + 1) * (k + 1) = k * (k + 1) + (k + 1) := Nat.succ_mul k (k + 1)
      omega
    have heq : k * (k + 1) + s + 3 = n := by omega
    let T := rectPart k s hk3 hs
    have hsat := T.family_nplus_saturated
    have hlen := rectPart_length_le k s hk3 hs
    rcases transport_spec heq T.family hsat with ⟨hsat', hlen'⟩
    refine ⟨transportFamily heq T.family, hsat'.1, hsat', ?_, ?_, ?_, ?_⟩
    · change 2 * (transportFamily heq T.family).length ≤ 31 * k + 20
      rw [hlen']; dsimp only [T]; have h1 := hlen.1; split at h1 <;> omega
    · change k % 2 = 1 → (transportFamily heq T.family).length ≤ 15 * k + 10
      intro hodd; rw [hlen']; exact hlen.2.1 hodd
    · change m = k * k → (transportFamily heq T.family).length ≤ 6 * k + 8
      intro hm
      have : k * k < k * (k + 1) := by rw [Nat.mul_succ]; omega
      omega
    · change m = k * (k + 1) → (transportFamily heq T.family).length ≤ 8 * k + 10
      intro hm; rw [hlen']; exact hlen.2.2 (by omega)

end NPlusSat

/-! ## Section 7: Recursive marker-extension theorem (`extend_by_sat`) -/

namespace NPlusSat

/-- All Boolean functions `Fin r → Bool` in a list of length `2^r`. -/
def allVecs : (r : Nat) → List (Fin r → Bool)
  | 0 => [fun x => Fin.elim0 x]
  | r + 1 =>
    let prev := allVecs r
    prev.map (fun f i => if h : i.val < r then f ⟨i.val, h⟩ else false) ++
    prev.map (fun f i => if h : i.val < r then f ⟨i.val, h⟩ else true)

theorem length_allVecs (r : Nat) : (allVecs r).length = 2 ^ r := by
  induction r with
  | zero => simp [allVecs]
  | succ r' ih =>
    simp [allVecs, ih, Nat.pow_succ, Nat.mul_two]

theorem mem_allVecs (r : Nat) (g : Fin r → Bool) :
    ∃ A ∈ allVecs r, SetEq A g := by
  induction r with
  | zero =>
    exact ⟨fun x => Fin.elim0 x, by simp [allVecs], fun x => Fin.elim0 x⟩
  | succ r' ih =>
    let g' : Fin r' → Bool := fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    rcases ih g' with ⟨A, hA, heq⟩
    cases hb : g ⟨r', Nat.lt_succ_self r'⟩
    · refine ⟨fun i => if h : i.val < r' then A ⟨i.val, h⟩ else false, ?_, fun i => ?_⟩
      · simp only [allVecs, List.mem_append, List.mem_map]
        exact Or.inl ⟨A, hA, rfl⟩
      · by_cases hi : i.val < r'
        · simp only [hi, ↓reduceDIte]; exact heq ⟨i.val, hi⟩
        · have he : i = ⟨r', Nat.lt_succ_self r'⟩ := Fin.ext (by have := i.isLt; dsimp only; omega)
          rw [he]; simp [hb]
    · refine ⟨fun i => if h : i.val < r' then A ⟨i.val, h⟩ else true, ?_, fun i => ?_⟩
      · simp only [allVecs, List.mem_append, List.mem_map]
        exact Or.inr ⟨A, hA, rfl⟩
      · by_cases hi : i.val < r'
        · simp only [hi, ↓reduceDIte]; exact heq ⟨i.val, hi⟩
        · have he : i = ⟨r', Nat.lt_succ_self r'⟩ := Fin.ext (by have := i.isLt; dsimp only; omega)
          rw [he]; simp [hb]

theorem setEq_refl {n : Nat} (A : Fin n → Bool) : SetEq A A := fun _ => rfl
theorem setEq_symm {n : Nat} {A B : Fin n → Bool} (h : SetEq A B) : SetEq B A := fun x => (h x).symm
theorem setEq_trans {n : Nat} {A B C : Fin n → Bool} (h1 : SetEq A B) (h2 : SetEq B C) :
    SetEq A C := fun x => (h1 x).trans (h2 x)

theorem isNPlus_congr {n : Nat} {a a' b b' c c' X X' Y Y' : Fin n → Bool}
    (ha : SetEq a a') (hb : SetEq b b') (hc : SetEq c c')
    (hX : SetEq X X') (hY : SetEq Y Y')
    (hnp : isNPlus a b c X Y) : isNPlus a' b' c' X' Y' := by
  have le_c : ∀ {u u' v v' : Fin n → Bool}, SetEq u u' → SetEq v v' → (leSet u v ↔ leSet u' v') := by
    intro u u' v v' hu hv
    constructor <;> intro h x hx
    · rw [← hv x]; apply h x; rw [hu x]; exact hx
    · rw [hv x]; apply h x; rw [← hu x]; exact hx
  have lt_c : ∀ {u u' v v' : Fin n → Bool}, SetEq u u' → SetEq v v' → ltSet u v → ltSet u' v' :=
    fun hu hv h => ⟨(le_c hu hv).mp h.1, fun hh => h.2 ((le_c hv hu).mpr hh)⟩
  have inc_c : ∀ {u u' v v' : Fin n → Bool}, SetEq u u' → SetEq v v' → incSet u v → incSet u' v' :=
    fun hu hv h => ⟨fun hh => h.1 ((le_c hu hv).mpr hh), fun hh => h.2 ((le_c hv hu).mpr hh)⟩
  exact ⟨lt_c ha hX hnp.1, lt_c hb hX hnp.2.1, lt_c hc hX hnp.2.2.1, lt_c hc hY hnp.2.2.2.1,
         inc_c ha hY hnp.2.2.2.2.1, inc_c hb hY hnp.2.2.2.2.2.1, inc_c hX hY hnp.2.2.2.2.2.2.1,
         inc_c ha hb hnp.2.2.2.2.2.2.2.1, inc_c ha hc hnp.2.2.2.2.2.2.2.2.1,
         inc_c hb hc hnp.2.2.2.2.2.2.2.2.2⟩

theorem empty_not_nplus_any {n : Nat} {a b c X Y : Fin n → Bool}
    (hnp : isNPlus a b c X Y) :
    ¬ SetEq a (emptySet n) ∧ ¬ SetEq b (emptySet n) ∧ ¬ SetEq c (emptySet n) ∧
    ¬ SetEq X (emptySet n) ∧ ¬ SetEq Y (emptySet n) := by
  have no_le : ∀ {u v : Fin n → Bool}, SetEq u (emptySet n) → leSet u v :=
    fun hu x hx => by rw [hu x] at hx; simp [emptySet] at hx
  refine ⟨fun h => hnp.2.2.2.2.2.2.2.1.1 (no_le h),
          fun h => hnp.2.2.2.2.2.2.2.1.2 (no_le h),
          fun h => hnp.2.2.2.2.2.2.2.2.1.2 (no_le h),
          fun h => hnp.2.2.2.2.2.2.1.1 (no_le h),
          fun h => hnp.2.2.2.2.2.2.1.2 (no_le h)⟩

theorem full_not_nplus_any {n : Nat} {a b c X Y : Fin n → Bool}
    (hnp : isNPlus a b c X Y) :
    ¬ SetEq a (fullSet n) ∧ ¬ SetEq b (fullSet n) ∧ ¬ SetEq c (fullSet n) ∧
    ¬ SetEq X (fullSet n) ∧ ¬ SetEq Y (fullSet n) := by
  have no_ge : ∀ {u v : Fin n → Bool}, SetEq v (fullSet n) → leSet u v :=
    fun hv x _ => by rw [hv x]; simp [fullSet]
  refine ⟨fun h => hnp.2.2.2.2.2.2.2.1.2 (no_ge h),
          fun h => hnp.2.2.2.2.2.2.2.1.1 (no_ge h),
          fun h => hnp.2.2.2.2.2.2.2.2.1.1 (no_ge h),
          fun h => hnp.2.2.2.2.2.2.1.2 (no_ge h),
          fun h => hnp.2.2.2.2.2.2.1.1 (no_ge h)⟩

noncomputable def greedySatAux {r : Nat} (F : List (Fin r → Bool)) :
    List (Fin r → Bool) → List (Fin r → Bool)
  | [] => F
  | Z :: rest =>
    haveI := Classical.propDecidable
    if isNPlusFree (Z :: F) then greedySatAux (Z :: F) rest
    else greedySatAux F rest

theorem greedySatAux_free {r : Nat} (F cs : List (Fin r → Bool)) (hf : isNPlusFree F) :
    isNPlusFree (greedySatAux F cs) := by
  induction cs generalizing F with
  | nil => exact hf
  | cons Z rest ih =>
    simp only [greedySatAux]
    split
    · rename_i hok; exact ih (Z :: F) hok
    · exact ih F hf

theorem greedySatAux_sub {r : Nat} (F cs : List (Fin r → Bool)) {A : Fin r → Bool}
    (hA : A ∈ F) : A ∈ greedySatAux F cs := by
  induction cs generalizing F with
  | nil => exact hA
  | cons Z rest ih =>
    simp only [greedySatAux]
    split
    · exact ih (Z :: F) (List.mem_cons_of_mem Z hA)
    · exact ih F hA

theorem greedySatAux_len {r : Nat} (F cs : List (Fin r → Bool)) :
    (greedySatAux F cs).length ≤ F.length + cs.length := by
  induction cs generalizing F with
  | nil => simp [greedySatAux]
  | cons Z rest ih =>
    simp only [greedySatAux]
    split
    · have := ih (Z :: F); simp only [List.length_cons] at this ⊢; omega
    · have := ih F; simp [List.length_cons]; omega

theorem greedySatAux_covers {r : Nat} (F cs : List (Fin r → Bool)) (Z : Fin r → Bool)
    (hZ : Z ∈ cs) :
    Z ∈ greedySatAux F cs ∨
    ∃ a b c X Y, a ∈ (Z :: greedySatAux F cs) ∧ b ∈ (Z :: greedySatAux F cs) ∧
      c ∈ (Z :: greedySatAux F cs) ∧ X ∈ (Z :: greedySatAux F cs) ∧
      Y ∈ (Z :: greedySatAux F cs) ∧ isNPlus a b c X Y := by
  induction cs generalizing F with
  | nil => cases hZ
  | cons W rest ih =>
    simp only [greedySatAux]
    cases List.mem_cons.mp hZ with
    | inl heq =>
      subst heq
      split
      · exact Or.inl (greedySatAux_sub (Z :: F) rest (List.mem_cons_self ..))
      · rename_i hbad
        right
        apply Classical.byContradiction
        intro hno; apply hbad
        intro a b c X Y ha hb hc hX hY hnp
        have lift : ∀ {u}, u ∈ (Z :: F) → u ∈ (Z :: greedySatAux F rest) := fun hu => by
          cases List.mem_cons.mp hu with
          | inl h => subst h; exact List.mem_cons_self ..
          | inr h => exact List.mem_cons_of_mem Z (greedySatAux_sub F rest h)
        exact hno ⟨a, b, c, X, Y, lift ha, lift hb, lift hc, lift hX, lift hY, hnp⟩
    | inr hrest =>
      split
      · exact ih (W :: F) hrest
      · exact ih F hrest

/-- Every `r : Nat` admits an N+-saturated family `H` of size `≤ 2^r` containing `∅` and `[r]` (up to `SetEq`). -/
theorem sat_exists_le_pow2 (r : Nat) :
    ∃ H : List (Fin r → Bool),
      (∃ A ∈ H, SetEq A (emptySet r)) ∧
      (∃ A ∈ H, SetEq A (fullSet r)) ∧
      isNPlusSaturated H ∧
      H.length ≤ 2 ^ r := by
  let H := greedySatAux [] (allVecs r)
  have hfree : isNPlusFree H := greedySatAux_free [] (allVecs r) (fun _ _ _ _ _ h => by cases h)
  have hsat : isNPlusSaturated H := by
    refine ⟨hfree, fun Z hnot => ?_⟩
    rcases mem_allVecs r Z with ⟨Z', hZ'mem, hZ'eq⟩
    have hnot' : ¬ ∃ A ∈ H, SetEq Z' A := fun ⟨A, hA, heq⟩ =>
      hnot ⟨A, hA, setEq_trans (setEq_symm hZ'eq) heq⟩
    rcases greedySatAux_covers [] (allVecs r) Z' hZ'mem with hin | ⟨a, b, c, X, Y, ha, hb, hc, hX, hY, hnp⟩
    · exact absurd ⟨Z', hin, setEq_refl Z'⟩ hnot'
    · let sw : (Fin r → Bool) → (Fin r → Bool) :=
        haveI := Classical.propDecidable
        fun u => if SetEq u Z' then Z else u
      have sw_eq : ∀ u, SetEq u (sw u) := fun u => by
        simp only [sw]; split
        · rename_i heq; exact setEq_trans heq hZ'eq
        · exact setEq_refl u
      have sw_mem : ∀ {u}, u ∈ (Z' :: H) → sw u ∈ (Z :: H) := fun hu => by
        cases List.mem_cons.mp hu with
        | inl h =>
          subst h; simp only [sw, setEq_refl, ↓reduceIte]; exact List.mem_cons_self ..
        | inr h =>
          simp only [sw]; split
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem Z h
      exact ⟨sw a, sw b, sw c, sw X, sw Y, sw_mem ha, sw_mem hb, sw_mem hc, sw_mem hX, sw_mem hY,
        isNPlus_congr (sw_eq a) (sw_eq b) (sw_eq c) (sw_eq X) (sw_eq Y) hnp⟩
  have hE0 : ∃ A ∈ H, SetEq A (emptySet r) := by
    apply Classical.byContradiction; intro hno
    rcases hsat.2 (emptySet r) (fun ⟨A, hA, heq⟩ => hno ⟨A, hA, setEq_symm heq⟩) with
      ⟨a, b, c, X, Y, ha, hb, hc, hX, hY, hnp⟩
    have hne := empty_not_nplus_any hnp
    have toH : ∀ {u}, u ∈ (emptySet r :: H) → ¬ SetEq u (emptySet r) → u ∈ H := fun hu hnu => by
      cases List.mem_cons.mp hu with
      | inl h => exact absurd (by subst h; exact setEq_refl _) hnu
      | inr h => exact h
    exact hfree a b c X Y (toH ha hne.1) (toH hb hne.2.1) (toH hc hne.2.2.1) (toH hX hne.2.2.2.1) (toH hY hne.2.2.2.2) hnp
  have hE1 : ∃ A ∈ H, SetEq A (fullSet r) := by
    apply Classical.byContradiction; intro hno
    rcases hsat.2 (fullSet r) (fun ⟨A, hA, heq⟩ => hno ⟨A, hA, setEq_symm heq⟩) with
      ⟨a, b, c, X, Y, ha, hb, hc, hX, hY, hnp⟩
    have hne := full_not_nplus_any hnp
    have toH : ∀ {u}, u ∈ (fullSet r :: H) → ¬ SetEq u (fullSet r) → u ∈ H := fun hu hnu => by
      cases List.mem_cons.mp hu with
      | inl h => exact absurd (by subst h; exact setEq_refl _) hnu
      | inr h => exact h
    exact hfree a b c X Y (toH ha hne.1) (toH hb hne.2.1) (toH hc hne.2.2.1) (toH hX hne.2.2.2.1) (toH hY hne.2.2.2.2) hnp
  have hlen : H.length ≤ 2 ^ r := by
    have := greedySatAux_len [] (allVecs r); rw [length_allVecs] at this; simp at this; exact this
  exact ⟨H, hE0, hE1, hsat, hlen⟩

def proj0 {n0 r : Nat} (A : Fin (n0 + r) → Bool) : Fin n0 → Bool :=
  fun x => A ⟨x.val, by omega⟩

def projE {n0 r : Nat} (A : Fin (n0 + r) → Bool) : Fin r → Bool :=
  fun t => A ⟨n0 + t.val, by omega⟩

def mkExt {n0 r : Nat} (A0 : Fin n0 → Bool) (S : Fin r → Bool) : Fin (n0 + r) → Bool :=
  fun x => if h : x.val < n0 then A0 ⟨x.val, h⟩ else S ⟨x.val - n0, by omega⟩

def prefE {r : Nat} (t : Nat) : Fin r → Bool :=
  fun s => decide (s.val < t)

theorem proj0_mkExt {n0 r : Nat} (A0 : Fin n0 → Bool) (S : Fin r → Bool) :
    SetEq (proj0 (mkExt A0 S)) A0 := fun x => by
  simp [proj0, mkExt, x.isLt]

theorem projE_mkExt {n0 r : Nat} (A0 : Fin n0 → Bool) (S : Fin r → Bool) :
    SetEq (projE (mkExt A0 S)) S := fun t => by
  simp only [projE, mkExt, show ¬ (n0 + t.val < n0) by omega, ↓reduceDIte]
  congr 1; apply Fin.ext; dsimp only; omega

theorem mkExt_proj_eq {n0 r : Nat} (A : Fin (n0 + r) → Bool) :
    SetEq (mkExt (proj0 A) (projE A)) A := fun x => by
  by_cases h : x.val < n0
  · simp [mkExt, proj0, h]
  · simp only [mkExt, projE, h, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp only; omega

theorem leSet_mkExt_iff {n0 r : Nat} {A0 B0 : Fin n0 → Bool} {S1 S2 : Fin r → Bool} :
    leSet (mkExt A0 S1) (mkExt B0 S2) ↔ leSet A0 B0 ∧ leSet S1 S2 := by
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun t ht => ?_⟩
    · have := h ⟨x.val, by omega⟩ (by simp [mkExt, x.isLt, hx])
      simp [mkExt, x.isLt] at this; exact this
    · have := h ⟨n0 + t.val, by omega⟩ (by
        simp only [mkExt, show ¬ (n0 + t.val < n0) by omega, ↓reduceDIte]
        have : (⟨n0 + t.val - n0, by omega⟩ : Fin r) = t := Fin.ext (by dsimp only; omega)
        rw [this]; exact ht)
      simp only [mkExt, show ¬ (n0 + t.val < n0) by omega, ↓reduceDIte] at this
      have hidx : (⟨n0 + t.val - n0, by omega⟩ : Fin r) = t := Fin.ext (by dsimp only; omega)
      rw [hidx] at this; exact this
  · rintro ⟨h0, hE⟩ x hx
    by_cases h : x.val < n0
    · simp only [mkExt, h, ↓reduceDIte] at hx ⊢; exact h0 _ hx
    · simp only [mkExt, h, ↓reduceDIte] at hx ⊢; exact hE _ hx

theorem leSet_ext_iff {n0 r : Nat} {A B : Fin (n0 + r) → Bool} :
    leSet A B ↔ leSet (proj0 A) (proj0 B) ∧ leSet (projE A) (projE B) := by
  constructor
  · intro h
    exact ⟨fun x hx => h _ hx, fun t ht => h _ ht⟩
  · rintro ⟨h0, hE⟩ x hx
    by_cases h : x.val < n0
    · exact h0 ⟨x.val, h⟩ hx
    · have := hE ⟨x.val - n0, by omega⟩ (by
        simp only [projE]; rw [show (⟨n0 + (x.val - n0), _⟩ : Fin (n0 + r)) = x from Fin.ext (by dsimp only; omega)]; exact hx)
      simp only [projE] at this
      rw [show (⟨n0 + (x.val - n0), _⟩ : Fin (n0 + r)) = x from Fin.ext (by dsimp only; omega)] at this; exact this

theorem incSet_of_proj0_inc {n0 r : Nat} {A B : Fin (n0 + r) → Bool}
    (h : incSet (proj0 A) (proj0 B)) : incSet A B :=
  ⟨fun hle => h.1 (leSet_ext_iff.mp hle).1, fun hle => h.2 (leSet_ext_iff.mp hle).1⟩

theorem ltSet_of_proj0_lt_projE_le {n0 r : Nat} {A B : Fin (n0 + r) → Bool}
    (h0 : ltSet (proj0 A) (proj0 B)) (hE : leSet (projE A) (projE B)) : ltSet A B :=
  ⟨leSet_ext_iff.mpr ⟨h0.1, hE⟩, fun hle => h0.2 (leSet_ext_iff.mp hle).1⟩

theorem prefE_zero_eq {r : Nat} : SetEq (prefE 0) (emptySet r) := fun s => by
  simp [prefE, emptySet]

theorem prefE_full_eq {r : Nat} : SetEq (prefE r) (fullSet r) := fun s => by
  simp [prefE, fullSet, s.isLt]

theorem prefE_chain {r : Nat} (t1 t2 : Nat) (_h1 : t1 ≤ r) (_h2 : t2 ≤ r) :
    leSet (prefE (r := r) t1) (prefE (r := r) t2) ∨ leSet (prefE (r := r) t2) (prefE (r := r) t1) := by
  by_cases h : t1 ≤ t2
  · left; intro s hs; simp only [prefE, decide_eq_true_eq] at hs ⊢; omega
  · right; intro s hs; simp only [prefE, decide_eq_true_eq] at hs ⊢; omega

theorem prefE_not_mem_gives_inc {r : Nat} {S : Fin r → Bool}
    (hnot : ∀ t, t ≤ r → ¬ SetEq S (prefE t)) :
    ∃ t, t ≤ r ∧ incSet S (prefE t) := by
  have hex_false : ∃ i : Fin r, S i = false := by
    apply Classical.byContradiction; intro hno
    apply hnot r (Nat.le_refl _)
    intro i; simp only [prefE, i.isLt, decide_true]
    cases h : S i with
    | false => exact absurd ⟨i, h⟩ hno
    | true => rfl
  rcases find_first_good (List.finRange r) (fun i => S i) (by
    rcases hex_false with ⟨i, hi⟩; exact ⟨i, List.mem_finRange i, hi⟩) with
    ⟨t, e, ht, he_mem, hSe_f, htake_f, hstep⟩
  have ht_le : t ≤ r := by
    have : (List.finRange r).length = r := List.length_finRange; omega
  have hfin_take : ∀ i : Fin r, i ∈ (List.finRange r).take t ↔ i.val < t := by
    intro i
    have hidx : ∀ m (hm : m ≤ r) (j : Fin r), j ∈ (List.finRange r).take m ↔ j.val < m := by
      intro m hm j
      have hlen : ((List.finRange r).take m).length = m := by rw [List.length_take, List.length_finRange]; omega
      constructor
      · intro hj
        rcases List.getElem_of_mem hj with ⟨idx, hidx_lt, heq⟩
        rw [List.getElem_take, List.getElem_finRange] at heq
        have := congrArg Fin.val heq; simp at this; omega
      · intro hj
        have hlt_len : j.val < ((List.finRange r).take m).length := by omega
        have heq : ((List.finRange r).take m)[j.val]'hlt_len = j := by
          rw [List.getElem_take, List.getElem_finRange]; exact Fin.ext rfl
        rw [← heq]; exact List.getElem_mem hlt_len
    exact hidx t ht_le i
  have he_val : e.val = t := by
    have h1 : ¬ (e.val < t) := fun hlt => by
      have := htake_f e ((hfin_take e).mpr hlt); simp [hSe_f] at this
    have h2 : ∀ j : Fin r, j.val < t + 1 → j.val < t ∨ j = e := fun j hj => by
      have hj' : j ∈ (List.finRange r).take (t + 1) := by
        have hidx : j.val < ((List.finRange r).take (t + 1)).length := by
          rw [List.length_take, List.length_finRange]; omega
        have heq : ((List.finRange r).take (t + 1))[j.val]'hidx = j := by
          rw [List.getElem_take, List.getElem_finRange]; exact Fin.ext rfl
        rw [← heq]; exact List.getElem_mem hidx
      rw [hstep j] at hj'
      rcases hj' with h | h
      · exact Or.inl ((hfin_take j).mp h)
      · exact Or.inr h
    have hlt_r : t < r := by
      have : (List.finRange r).length = r := List.length_finRange; omega
    rcases h2 ⟨t, hlt_r⟩ (Nat.lt_succ_self t) with hbad | heq
    · dsimp only at hbad; omega
    · have := congrArg Fin.val heq; simp at this; exact this.symm
  have hex_true : ∃ j : Fin r, ¬ (j.val < t + 1) ∧ S j = true := by
    apply Classical.byContradiction; intro hno
    apply hnot t ht_le
    intro j
    by_cases hlt : j.val < t
    · have hjS : S j = true := htake_f j ((hfin_take j).mpr hlt)
      simp [prefE, hlt, hjS]
    · by_cases heq : j = e
      · subst heq; simp [prefE, he_val, hSe_f]
      · have hgt : ¬ (j.val < t + 1) := by
          intro hlt1; have := congrArg Fin.val (show j = e from Fin.ext (by omega)); omega
        have hjf : S j = false := by cases h : S j; rfl; exact absurd ⟨j, hgt, h⟩ hno
        simp [prefE, hlt, hjf]
  rcases hex_true with ⟨j, hjn, hSj⟩
  exact ⟨t + 1, by omega,
    incSet_of_witness j hSj (by simp [prefE, hjn])
      e (by simp [prefE, he_val]) hSe_f⟩

def extBaseList {n0 : Nat} (T : ThreePart n0) (r : Nat) (i : Fin 3) : List (Fin (n0 + r) → Bool) :=
  ((List.range (T.numParts i)).map (fun c =>
    (List.range ((T.lowEx i c).length + 1)).map (fun t => mkExt (T.lowSet i c t) (emptySet r)) ++
    (sublists (T.hiEx i c)).map (fun sub => mkExt (T.hiSet i c sub) (fullSet r)))).flatten

def extFiList {n0 : Nat} (T : ThreePart n0) (r : Nat) (H : List (Fin r → Bool)) (i : Fin 3) :
    List (Fin (n0 + r) → Bool) :=
  (List.range (r + 1)).map (fun t => mkExt (T.pairSet i) (prefE t)) ++
  H.map (fun S => mkExt (T.topGSet i) S) ++
  extBaseList T r i

def extFamily {n0 : Nat} (T : ThreePart n0) (r : Nat) (H : List (Fin r → Bool)) :
    List (Fin (n0 + r) → Bool) :=
  [emptySet (n0 + r), fullSet (n0 + r)] ++
  extFiList T r H 0 ++ extFiList T r H 1 ++ extFiList T r H 2

theorem length_extFiList {n0 : Nat} (T : ThreePart n0) (r : Nat) (H : List (Fin r → Bool)) (i : Fin 3) :
    (extFiList T r H i).length =
      (r + 1) + H.length +
      ((List.range (T.numParts i)).map
        (fun c => (T.lowEx i c).length + 1 + 2 ^ (T.hiEx i c).length)).sum := by
  unfold extFiList extBaseList
  rw [List.length_append, List.length_append, List.length_map, List.length_map, List.length_range, length_flatten_map]
  congr 1
  exact Nat.le_antisymm
    (sum_range_le_sum _ _ _ (fun c _ => by simp [length_sublists]))
    (sum_range_le_sum _ _ _ (fun c _ => by simp [length_sublists]))

theorem length_extFamily {n0 : Nat} (T : ThreePart n0) (r : Nat) (H : List (Fin r → Bool)) :
    (extFamily T r H).length + 6 = T.family.length + 3 * (r + 1) + 3 * H.length := by
  unfold extFamily
  simp only [List.length_append, List.length_cons, List.length_nil,
             length_extFiList, ThreePart.length_family, ThreePart.length_FiList]
  omega

-- Alias `gWithW` isn't a field of `ThreePart`; it's `topGSet`! Define a tiny local abbreviation or use `topGSet`.
theorem extFamily_spec {n0 : Nat} (T : ThreePart n0) (r : Nat) (hr : 1 ≤ r)
    (H : List (Fin r → Bool))
    (hE0 : ∃ A ∈ H, SetEq A (emptySet r))
    (hE1 : ∃ A ∈ H, SetEq A (fullSet r))
    (hHsat : isNPlusSaturated H) :
    isNPlusSaturated (extFamily T r H) ∧
    (extFamily T r H).length + 6 = T.family.length + 3 * (r + 1) + 3 * H.length := by
  refine ⟨⟨?_, ?_⟩, length_extFamily T r H⟩
  · -- Part 1: isNPlusFree (extFamily T r H)
    intro a b c X Y ha hb hc hX hY hnp
    have hmem : ∀ {A : Fin (n0 + r) → Bool}, A ∈ extFamily T r H →
        A = emptySet (n0 + r) ∨ A = fullSet (n0 + r) ∨
        ∃ i : Fin 3,
          (∃ c t, c < T.numParts i ∧ t ≤ (T.lowEx i c).length ∧ A = mkExt (T.lowSet i c t) (emptySet r)) ∨
          (∃ c sub, c < T.numParts i ∧ sub ∈ sublists (T.hiEx i c) ∧ A = mkExt (T.hiSet i c sub) (fullSet r)) ∨
          (∃ t, t ≤ r ∧ A = mkExt (T.pairSet i) (prefE t)) ∨
          (∃ S, S ∈ H ∧ A = mkExt (T.topGSet i) S) := by
      intro A hA
      unfold extFamily at hA
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hA
      have unpack : ∀ {i : Fin 3}, A ∈ extFiList T r H i →
          (∃ c t, c < T.numParts i ∧ t ≤ (T.lowEx i c).length ∧ A = mkExt (T.lowSet i c t) (emptySet r)) ∨
          (∃ c sub, c < T.numParts i ∧ sub ∈ sublists (T.hiEx i c) ∧ A = mkExt (T.hiSet i c sub) (fullSet r)) ∨
          (∃ t, t ≤ r ∧ A = mkExt (T.pairSet i) (prefE t)) ∨
          (∃ S, S ∈ H ∧ A = mkExt (T.topGSet i) S) := by
        intro i hi
        unfold extFiList extBaseList at hi
        simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_flatten] at hi
        rcases hi with (⟨t, ht, rfl⟩ | ⟨S, hS, rfl⟩) | ⟨L, ⟨cl, hcl, rfl⟩, hAL⟩
        · exact Or.inr (Or.inr (Or.inl ⟨t, by omega, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨S, hS, rfl⟩))
        · simp only [List.mem_append, List.mem_map, List.mem_range] at hAL
          rcases hAL with ⟨t, ht, rfl⟩ | ⟨sub, hs, rfl⟩
          · exact Or.inl ⟨cl, t, hcl, by omega, rfl⟩
          · exact Or.inr (Or.inl ⟨cl, sub, hcl, hs, rfl⟩)
      rcases hA with (((rfl | rfl) | h0) | h1) | h2
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨0, unpack h0⟩)
      · exact Or.inr (Or.inr ⟨1, unpack h1⟩)
      · exact Or.inr (Or.inr ⟨2, unpack h2⟩)
    -- Strip emptySet and fullSet
    have strip : ∀ {A : Fin (n0 + r) → Bool}, A ∈ extFamily T r H →
        ¬ SetEq A (emptySet (n0 + r)) → ¬ SetEq A (fullSet (n0 + r)) →
        ∃ i : Fin 3,
          (∃ c t, c < T.numParts i ∧ t ≤ (T.lowEx i c).length ∧ A = mkExt (T.lowSet i c t) (emptySet r)) ∨
          (∃ c sub, c < T.numParts i ∧ sub ∈ sublists (T.hiEx i c) ∧ A = mkExt (T.hiSet i c sub) (fullSet r)) ∨
          (∃ t, t ≤ r ∧ A = mkExt (T.pairSet i) (prefE t)) ∨
          (∃ S, S ∈ H ∧ A = mkExt (T.topGSet i) S) := fun hA h0 h1 => by
      rcases hmem hA with rfl | rfl | hi
      · exact absurd (setEq_refl _) h0
      · exact absurd (setEq_refl _) h1
      · exact hi
    have ne0 := empty_not_nplus_any hnp
    have ne1 := full_not_nplus_any hnp
    have mA := strip ha ne0.1 ne1.1
    have mB := strip hb ne0.2.1 ne1.2.1
    have mC := strip hc ne0.2.2.1 ne1.2.2.1
    have mX := strip hX ne0.2.2.2.1 ne1.2.2.2.1
    have mY := strip hY ne0.2.2.2.2 ne1.2.2.2.2
    have proj_memFi : ∀ {A i},
        ((∃ c t, c < T.numParts i ∧ t ≤ (T.lowEx i c).length ∧ A = mkExt (T.lowSet i c t) (emptySet r)) ∨
         (∃ c sub, c < T.numParts i ∧ sub ∈ sublists (T.hiEx i c) ∧ A = mkExt (T.hiSet i c sub) (fullSet r)) ∨
         (∃ t, t ≤ r ∧ A = mkExt (T.pairSet i) (prefE t)) ∨
         (∃ S, S ∈ H ∧ A = mkExt (T.topGSet i) S)) →
        ∃ A0, T.MemFi i A0 ∧ SetEq (proj0 A) A0 := by
      rintro A i (⟨c, t, hc, ht, rfl⟩ | ⟨c, sub, hc, hs, rfl⟩ | ⟨t, _, rfl⟩ | ⟨S, _, rfl⟩)
      · exact ⟨T.lowSet i c t, ThreePart.MemFi.low c t hc ht, proj0_mkExt _ _⟩
      · exact ⟨T.hiSet i c sub, ThreePart.MemFi.hi c sub hc hs, proj0_mkExt _ _⟩
      · exact ⟨T.pairSet i, ThreePart.MemFi.pair, proj0_mkExt _ _⟩
      · exact ⟨T.topGSet i, ThreePart.MemFi.topG, proj0_mkExt _ _⟩
    -- Every comparability forces the same partition index i!
    have to_mem : ∀ {A i},
        ((∃ c t, c < T.numParts i ∧ t ≤ (T.lowEx i c).length ∧ A = mkExt (T.lowSet i c t) (emptySet r)) ∨
         (∃ c sub, c < T.numParts i ∧ sub ∈ sublists (T.hiEx i c) ∧ A = mkExt (T.hiSet i c sub) (fullSet r)) ∨
         (∃ t, t ≤ r ∧ A = mkExt (T.pairSet i) (prefE t)) ∨
         (∃ S, S ∈ H ∧ A = mkExt (T.topGSet i) S)) →
        (i, A) = (i, A) := fun _ => rfl
    rcases mX with ⟨iX, hX'⟩
    rcases mA with ⟨iA, hA'⟩
    rcases mB with ⟨iB, hB'⟩
    rcases mC with ⟨iC, hC'⟩
    rcases mY with ⟨iY, hY'⟩
    rcases proj_memFi hX' with ⟨X0, mX0, eX0⟩
    rcases proj_memFi hA' with ⟨A0, mA0, eA0⟩
    rcases proj_memFi hB' with ⟨B0, mB0, eB0⟩
    rcases proj_memFi hC' with ⟨C0, mC0, eC0⟩
    rcases proj_memFi hY' with ⟨Y0, mY0, eY0⟩
    have eq_of_le : ∀ {i j : Fin 3} {u v : Fin (n0 + r) → Bool} {u0 v0 : Fin n0 → Bool}, T.MemFi i u0 → T.MemFi j v0 →
        SetEq (proj0 u) u0 → SetEq (proj0 v) v0 → leSet u v → i = j := by
      intro i j u v u0 v0 hu hv eu ev hle
      by_cases h : i = j; exact h
      exact absurd (fun x hx => by
        rw [← ev x]; exact (leSet_ext_iff.mp hle).1 x (by rw [eu x]; exact hx))
        (T.cross_not_le h hu hv)
    have hAX : iA = iX := eq_of_le mA0 mX0 eA0 eX0 hnp.1.1
    have hBX : iB = iX := eq_of_le mB0 mX0 eB0 eX0 hnp.2.1.1
    have hCX : iC = iX := eq_of_le mC0 mX0 eC0 eX0 hnp.2.2.1.1
    have hCY : iC = iY := eq_of_le mC0 mY0 eC0 eY0 hnp.2.2.2.1.1
    rw [← hAX] at hX' mX0
    rw [hBX, ← hAX] at hB' mB0
    rw [hCX, ← hAX] at hC' mC0
    rw [← hCY, hCX, ← hAX] at hY' mY0
    clear iX iB iC iY hAX hBX hCX hCY
    -- Helper: if u < v in extFiList i, rule out impossible pairs!
    have no_lt_pair_low : ∀ {c t tp}, c < T.numParts iA →
        ¬ leSet (mkExt (T.pairSet iA) (prefE tp)) (mkExt (T.lowSet iA c t) (emptySet r)) := by
      intro c t tp hc hle
      exact T.pair_not_le_low hc (leSet_mkExt_iff.mp hle).1
    have no_lt_low_pair : ∀ {c t tp}, c < T.numParts iA →
        ¬ leSet (mkExt (T.lowSet iA c t) (emptySet r)) (mkExt (T.pairSet iA) (prefE tp)) := by
      intro c t tp hc hle
      exact T.low_not_le_pair hc (leSet_mkExt_iff.mp hle).1
    have no_lt_hi_other : ∀ {c sub} {v0 S}, c < T.numParts iA →
        sub ∈ sublists (T.hiEx iA c) →
        (∃ c' t', c' < T.numParts iA ∧ v0 = T.lowSet iA c' t') ∨
        v0 = T.pairSet iA ∨ v0 = T.topGSet iA →
        ¬ leSet (mkExt (T.hiSet iA c sub) (fullSet r)) (mkExt v0 S) := by
      intro c sub v0 S hc hs hv hle
      have h0 := (leSet_mkExt_iff.mp hle).1
      rcases hv with ⟨c', t', hc', rfl⟩ | rfl | rfl
      · exact T.hi_not_le_low hc' h0
      · exact T.hi_not_le_pair hc h0
      · exact T.hi_not_le_topG h0
    have lt_low_topG : ∀ {c t S}, c < T.numParts iA →
        leSet (mkExt (T.lowSet iA c t) (emptySet r)) (mkExt (T.topGSet iA) S) := fun hc =>
      leSet_mkExt_iff.mpr ⟨T.low_le_topG hc, fun _ h => by simp [emptySet] at h⟩
    have lt_pair_hi : ∀ {tp c sub},
        leSet (mkExt (T.pairSet iA) (prefE tp)) (mkExt (T.hiSet iA c sub) (fullSet r)) :=
      leSet_mkExt_iff.mpr ⟨T.pair_le_hi, fun _ _ => by simp [fullSet]⟩
    -- Now split on X's kind!
    rcases hX' with ⟨cX, tX, hcX, htX, rfl⟩ | ⟨cX, subX, hcX, hsX, rfl⟩ | ⟨tX, htX, rfl⟩ | ⟨SX, hSX, rfl⟩
    · -- X = lowSet iA cX tX: everything below X is lowSet iA cX t' (a chain!), impossible!
      have sub_chain : ∀ {u}, (∃ c t, c < T.numParts iA ∧ t ≤ (T.lowEx iA c).length ∧ u = mkExt (T.lowSet iA c t) (emptySet r)) ∨
          (∃ c sub, c < T.numParts iA ∧ sub ∈ sublists (T.hiEx iA c) ∧ u = mkExt (T.hiSet iA c sub) (fullSet r)) ∨
          (∃ t, t ≤ r ∧ u = mkExt (T.pairSet iA) (prefE t)) ∨
          (∃ S, S ∈ H ∧ u = mkExt (T.topGSet iA) S) →
          leSet u (mkExt (T.lowSet iA cX tX) (emptySet r)) →
          ∃ t, u = mkExt (T.lowSet iA cX t) (emptySet r) := by
        rintro u (⟨c, t, hc, _, rfl⟩ | ⟨c, sub, hc, hs, rfl⟩ | ⟨tp, _, rfl⟩ | ⟨S, _, rfl⟩) hle
        · have h0 := (leSet_mkExt_iff.mp hle).1
          by_cases heq : c = cX; subst heq; exact ⟨t, rfl⟩
          exact absurd (T.low_le_low_eq_c hc hcX h0) heq
        · exact absurd hle (no_lt_hi_other hc hs (Or.inl ⟨cX, tX, hcX, rfl⟩))
        · exact absurd hle (no_lt_pair_low hcX)
        · exact absurd (leSet_mkExt_iff.mp hle).1 (T.topG_not_le_low hcX)
      rcases sub_chain hA' hnp.1.1 with ⟨tA, rfl⟩
      rcases sub_chain hB' hnp.2.1.1 with ⟨tB, rfl⟩
      rcases T.low_chain_comp (i := iA) (c := cX) (t1 := tA) (t2 := tB) with h | h
      · exact hnp.2.2.2.2.2.2.2.1.1 (leSet_mkExt_iff.mpr ⟨h, fun _ hx => hx⟩)
      · exact hnp.2.2.2.2.2.2.2.1.2 (leSet_mkExt_iff.mpr ⟨h, fun _ hx => hx⟩)
    · -- X = hiSet iA cX subX: every u < X is lowSet (c ≠ cX) or pairSet (chain)!
      have sub_X : ∀ {u}, (∃ c t, c < T.numParts iA ∧ t ≤ (T.lowEx iA c).length ∧ u = mkExt (T.lowSet iA c t) (emptySet r)) ∨
          (∃ c sub, c < T.numParts iA ∧ sub ∈ sublists (T.hiEx iA c) ∧ u = mkExt (T.hiSet iA c sub) (fullSet r)) ∨
          (∃ t, t ≤ r ∧ u = mkExt (T.pairSet iA) (prefE t)) ∨
          (∃ S, S ∈ H ∧ u = mkExt (T.topGSet iA) S) →
          ltSet u (mkExt (T.hiSet iA cX subX) (fullSet r)) →
          (∃ c t, c < T.numParts iA ∧ c ≠ cX ∧ t ≤ (T.lowEx iA c).length ∧ u = mkExt (T.lowSet iA c t) (emptySet r)) ∨
          (∃ t, t ≤ r ∧ u = mkExt (T.pairSet iA) (prefE t)) ∨
          (∃ sub, sub ∈ sublists (T.hiEx iA cX) ∧ u = mkExt (T.hiSet iA cX sub) (fullSet r)) := by
        rintro u (⟨c, t, hc, ht, rfl⟩ | ⟨c, sub, hc, hs, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨S, _, rfl⟩) hlt
        · by_cases heq : c = cX
          · subst heq; exact absurd (leSet_mkExt_iff.mp hlt.1).1 (T.low_not_le_hi_same hc hsX)
          · exact Or.inl ⟨c, t, hc, heq, ht, rfl⟩
        · by_cases heq : c = cX
          · subst heq; exact Or.inr (Or.inr ⟨sub, hs, rfl⟩)
          · exact absurd (leSet_mkExt_iff.mp hlt.1).1 (T.hi_not_le_hi_of_ne hc hcX heq hsX)
        · exact Or.inr (Or.inl ⟨t, ht, rfl⟩)
        · exact absurd (leSet_mkExt_iff.mp hlt.1).1 (T.topG_not_le_hi hcX hsX)
      -- Helper: if u = hiSet cX sub_u is < X, it cannot be in {a, b, c} together with low/pair unless all 3 are in hiSet cX, contradicting no_nplus_in_sublists_le2!
      have sA := sub_X hA' hnp.1
      have sB := sub_X hB' hnp.2.1
      have sC := sub_X hC' hnp.2.2.1
      -- Actually, no two hiSet cX can be < X AND inc with each other because |hiEx cX| <= 2 => ≤ 2 incomparable, and NO pairSet/lowSet is incomparable with hiSet cX sub? Wait: lowSet (c ≠ cX) < hiSet cX sub ALWAYS, pairSet < hiSet cX sub ALWAYS!
      have low_lt_hi_cX : ∀ {c t sub}, c < T.numParts iA → c ≠ cX → sub ∈ sublists (T.hiEx iA cX) →
          leSet (mkExt (T.lowSet iA c t) (emptySet r)) (mkExt (T.hiSet iA cX sub) (fullSet r)) := fun hc hne _ =>
        leSet_mkExt_iff.mpr ⟨T.low_le_hi_of_ne hc hcX hne, fun _ hx => by simp [emptySet] at hx⟩
      -- Therefore {a, b, c} cannot mix hiSet with lowSet/pairSet!
      have no_hi_in_abc : ∀ {u v},
          (∃ sub, sub ∈ sublists (T.hiEx iA cX) ∧ u = mkExt (T.hiSet iA cX sub) (fullSet r)) →
          ((∃ c t, c < T.numParts iA ∧ c ≠ cX ∧ t ≤ (T.lowEx iA c).length ∧ v = mkExt (T.lowSet iA c t) (emptySet r)) ∨
           (∃ t, t ≤ r ∧ v = mkExt (T.pairSet iA) (prefE t))) →
          ¬ incSet u v := by
        rintro u v ⟨sub, hs, rfl⟩ (⟨c, t, hc, hne, _, rfl⟩ | ⟨t, _, rfl⟩) hinc
        · exact hinc.2 (low_lt_hi_cX hc hne hs)
        · exact hinc.2 lt_pair_hi
      have all_low_or_pair :
          ((∃ c t, c < T.numParts iA ∧ c ≠ cX ∧ t ≤ (T.lowEx iA c).length ∧ a = mkExt (T.lowSet iA c t) (emptySet r)) ∨
           (∃ t, t ≤ r ∧ a = mkExt (T.pairSet iA) (prefE t))) ∧
          ((∃ c t, c < T.numParts iA ∧ c ≠ cX ∧ t ≤ (T.lowEx iA c).length ∧ b = mkExt (T.lowSet iA c t) (emptySet r)) ∨
           (∃ t, t ≤ r ∧ b = mkExt (T.pairSet iA) (prefE t))) ∧
          ((∃ cp t, cp < T.numParts iA ∧ cp ≠ cX ∧ t ≤ (T.lowEx iA cp).length ∧ c = mkExt (T.lowSet iA cp t) (emptySet r)) ∨
           (∃ t, t ≤ r ∧ c = mkExt (T.pairSet iA) (prefE t))) := by
        rcases sA with ha1 | ha2 | ha3
        · rcases sB with hb1 | hb2 | hb3
          · rcases sC with hc1 | hc2 | hc3
            · exact ⟨Or.inl ha1, Or.inl hb1, Or.inl hc1⟩
            · exact ⟨Or.inl ha1, Or.inl hb1, Or.inr hc2⟩
            · exact absurd (incSet_symm hnp.2.2.2.2.2.2.2.2.1) (no_hi_in_abc hc3 (Or.inl ha1))
          · rcases sC with hc1 | hc2 | hc3
            · exact ⟨Or.inl ha1, Or.inr hb2, Or.inl hc1⟩
            · exact ⟨Or.inl ha1, Or.inr hb2, Or.inr hc2⟩
            · exact absurd (incSet_symm hnp.2.2.2.2.2.2.2.2.1) (no_hi_in_abc hc3 (Or.inl ha1))
          · exact absurd (incSet_symm hnp.2.2.2.2.2.2.2.1) (no_hi_in_abc hb3 (Or.inl ha1))
        · rcases sB with hb1 | hb2 | hb3
          · rcases sC with hc1 | hc2 | hc3
            · exact ⟨Or.inr ha2, Or.inl hb1, Or.inl hc1⟩
            · exact ⟨Or.inr ha2, Or.inl hb1, Or.inr hc2⟩
            · exact absurd (incSet_symm hnp.2.2.2.2.2.2.2.2.1) (no_hi_in_abc hc3 (Or.inr ha2))
          · rcases sC with hc1 | hc2 | hc3
            · exact ⟨Or.inr ha2, Or.inr hb2, Or.inl hc1⟩
            · exact ⟨Or.inr ha2, Or.inr hb2, Or.inr hc2⟩
            · exact absurd (incSet_symm hnp.2.2.2.2.2.2.2.2.1) (no_hi_in_abc hc3 (Or.inr ha2))
          · exact absurd (incSet_symm hnp.2.2.2.2.2.2.2.1) (no_hi_in_abc hb3 (Or.inr ha2))
        · rcases sB with hb1 | hb2 | hb3
          · exact absurd hnp.2.2.2.2.2.2.2.1 (no_hi_in_abc ha3 (Or.inl hb1))
          · exact absurd hnp.2.2.2.2.2.2.2.1 (no_hi_in_abc ha3 (Or.inr hb2))
          · rcases sC with hc1 | hc2 | hc3
            · exact absurd hnp.2.2.2.2.2.2.2.2.1 (no_hi_in_abc ha3 (Or.inl hc1))
            · exact absurd hnp.2.2.2.2.2.2.2.2.1 (no_hi_in_abc ha3 (Or.inr hc2))
            · rcases ha3 with ⟨sa, hsa, rfl⟩; rcases hb3 with ⟨sb, hsb, rfl⟩; rcases hc3 with ⟨sc, hsc, rfl⟩
              have hlt_sub : ∀ {s1 s2}, s1 ∈ sublists (T.hiEx iA cX) → s2 ∈ sublists (T.hiEx iA cX) →
                  (leSet (mkExt (T.hiSet iA cX s1) (fullSet r)) (mkExt (T.hiSet iA cX s2) (fullSet r)) ↔
                   ∀ z, z ∈ s1 → z ∈ s2) := fun h1 h2 => by
                rw [leSet_mkExt_iff, T.hi_le_hi_same_iff hcX h1 h2]
                exact ⟨fun h => h.1, fun h => ⟨h, fun _ hx => hx⟩⟩
              exfalso
              rcases hY' with ⟨cY, tY, hcY, _, rfl⟩ | ⟨cY, sY, hcY, hsY, rfl⟩ | ⟨tY, _, rfl⟩ | ⟨SY, _, rfl⟩
              · exact no_lt_hi_other hcX hsc (Or.inl ⟨cY, tY, hcY, rfl⟩) hnp.2.2.2.1.1
              · by_cases heq : cY = cX
                · rw [heq] at hsY
                  exact no_nplus_in_sublists_le2 (T.hiEx_len_le2 iA cX hcX) hsa hsb hsc hsX hsY
                    ((hlt_sub hsa hsX).mp hnp.1.1)
                    ((hlt_sub hsb hsX).mp hnp.2.1.1)
                    ((hlt_sub hsc hsX).mp hnp.2.2.1.1)
                    ((hlt_sub hsc hsY).mp (by rw [heq] at hnp; exact hnp.2.2.2.1.1))
                    (fun hh => hnp.2.2.2.2.2.2.2.1.1 ((hlt_sub hsa hsb).mpr hh))
                    (fun hh => hnp.2.2.2.2.2.2.2.1.2 ((hlt_sub hsb hsa).mpr hh))
                    (fun hh => hnp.2.2.2.2.2.2.2.2.1.1 ((hlt_sub hsa hsc).mpr hh))
                    (fun hh => hnp.2.2.2.2.2.2.2.2.1.2 ((hlt_sub hsc hsa).mpr hh))
                    (fun hh => hnp.2.2.2.2.2.2.2.2.2.1 ((hlt_sub hsb hsc).mpr hh))
                    (fun hh => hnp.2.2.2.2.2.2.2.2.2.2 ((hlt_sub hsc hsb).mpr hh))
                    (fun hh => hnp.2.2.2.2.1.1 (by rw [heq]; exact (hlt_sub hsa hsY).mpr hh))
                    (fun hh => hnp.2.2.2.2.2.1.1 (by rw [heq]; exact (hlt_sub hsb hsY).mpr hh))
                    (fun hh => hnp.2.2.2.2.2.2.1.1 (by rw [heq]; exact (hlt_sub hsX hsY).mpr hh))
                    (fun hh => hnp.2.2.2.2.2.2.1.2 (by rw [heq]; exact (hlt_sub hsY hsX).mpr hh))
                · exact T.hi_not_le_hi_of_ne hcX hcY (Ne.symm heq) hsY (leSet_mkExt_iff.mp hnp.2.2.2.1.1).1
              · exact no_lt_hi_other hcX hsc (Or.inr (Or.inl rfl)) hnp.2.2.2.1.1
              · exact T.hi_not_le_topG (leSet_mkExt_iff.mp hnp.2.2.2.1.1).1
      -- Helper: at most one of {a, b, c} is pairSet (since pairSet is a chain over prefE)
      have no_two_pair : ∀ {t1 t2 : Nat}, t1 ≤ r → t2 ≤ r →
          ¬ incSet (@mkExt n0 r (T.pairSet iA) (prefE t1)) (@mkExt n0 r (T.pairSet iA) (prefE t2)) := by
        intro t1 t2 h1 h2 hinc
        rcases prefE_chain t1 t2 h1 h2 with h | h
        · exact hinc.1 (leSet_mkExt_iff.mpr ⟨leSet_refl _, h⟩)
        · exact hinc.2 (leSet_mkExt_iff.mpr ⟨leSet_refl _, h⟩)
      -- Now split on Y's kind!
      rcases hY' with ⟨cY, tY, hcY, _, rfl⟩ | ⟨cY, sY, hcY, hsY, rfl⟩ | ⟨tY, htY, rfl⟩ | ⟨SY, _, rfl⟩
      · -- Y = lowSet cY tY: only lowSet cY can be < Y, so c is lowSet cY, and a, b must be inc with Y => neither is lowSet cY.
        rcases all_low_or_pair.2.2 with ⟨cc, tc, hcc, hccX, _, rfl⟩ | ⟨tc, _, rfl⟩
        · have heq : cc = cY := by
            by_cases h : cc = cY; exact h
            exact absurd (T.low_le_low_eq_c hcc hcY (leSet_mkExt_iff.mp hnp.2.2.2.1.1).1) h
          subst heq
          -- Now a, b are < X and inc with c = lowSet cY tc and inc with Y = lowSet cY tY.
          -- If a = lowSet cY ta, a and c are in same chain => contradiction!
          -- So neither a nor b is lowSet cY. Also neither is pairSet? Wait: if Y = lowSet cY tY, then
          -- X = hiSet cX subX and Y = lowSet cY tY: since cY ≠ cX, Y < X!! Contradiction!
          exact hnp.2.2.2.2.2.2.1.2 (low_lt_hi_cX hcY hccX hsX)
        · exact absurd hnp.2.2.2.1.1 (no_lt_pair_low hcY)
      · -- Y = hiSet cY sY:
        by_cases heq : cY = cX
        · subst heq
          -- Every lowSet (c ≠ cX) and every pairSet is < Y! Contradicts a ⊥ Y!
          rcases all_low_or_pair.1 with ⟨ca, ta, hca, hcaX, _, rfl⟩ | ⟨ta, _, rfl⟩
          · exact hnp.2.2.2.2.1.1 (low_lt_hi_cX hca hcaX hsY)
          · exact hnp.2.2.2.2.1.1 lt_pair_hi
        · -- cY ≠ cX: every lowSet (c ≠ cY) and every pairSet is < Y!
          -- Since a ⊥ Y and b ⊥ Y, both a and b MUST be lowSet cY!
          -- But lowSet cY is a chain, contradicting a ⊥ b!!
          have must_cY : ∀ {u},
              ((∃ c t, c < T.numParts iA ∧ c ≠ cX ∧ t ≤ (T.lowEx iA c).length ∧ u = mkExt (T.lowSet iA c t) (emptySet r)) ∨
               (∃ t, t ≤ r ∧ u = mkExt (T.pairSet iA) (prefE t))) →
              incSet u (mkExt (T.hiSet iA cY sY) (fullSet r)) →
              ∃ t, u = mkExt (T.lowSet iA cY t) (emptySet r) := by
            rintro u (⟨c, t, hc, _, _, rfl⟩ | ⟨t, _, rfl⟩) hinc
            · by_cases hc' : c = cY; subst hc'; exact ⟨t, rfl⟩
              exact absurd (leSet_mkExt_iff.mpr ⟨T.low_le_hi_of_ne hc hcY hc', fun _ hx => by simp [emptySet] at hx⟩) hinc.1
            · exact absurd lt_pair_hi hinc.1
          rcases must_cY all_low_or_pair.1 hnp.2.2.2.2.1 with ⟨ta, rfl⟩
          rcases must_cY all_low_or_pair.2.1 hnp.2.2.2.2.2.1 with ⟨tb, rfl⟩
          rcases T.low_chain_comp (i := iA) (c := cY) (t1 := ta) (t2 := tb) with h | h
          · exact hnp.2.2.2.2.2.2.2.1.1 (leSet_mkExt_iff.mpr ⟨h, fun _ hx => hx⟩)
          · exact hnp.2.2.2.2.2.2.2.1.2 (leSet_mkExt_iff.mpr ⟨h, fun _ hx => hx⟩)
      · -- Y = pairSet iA (prefE tY): Y < X = hiSet cX subX! Contradiction!
        exact hnp.2.2.2.2.2.2.1.2 lt_pair_hi
      · -- Y = topGSet iA SY: every lowSet c is < Y! Since a ⊥ Y, a must be pairSet! Same for b!
        have must_pair : ∀ {u},
            ((∃ c t, c < T.numParts iA ∧ c ≠ cX ∧ t ≤ (T.lowEx iA c).length ∧ u = mkExt (T.lowSet iA c t) (emptySet r)) ∨
             (∃ t, t ≤ r ∧ u = mkExt (T.pairSet iA) (prefE t))) →
            incSet u (mkExt (T.topGSet iA) SY) →
            ∃ t, t ≤ r ∧ u = mkExt (T.pairSet iA) (prefE t) := by
          rintro u (⟨c, t, hc, _, _, rfl⟩ | ⟨t, ht, rfl⟩) hinc
          · exact absurd (lt_low_topG hc) hinc.1
          · exact ⟨t, ht, rfl⟩
        rcases must_pair all_low_or_pair.1 hnp.2.2.2.2.1 with ⟨ta, hta, rfl⟩
        rcases must_pair all_low_or_pair.2.1 hnp.2.2.2.2.2.1 with ⟨tb, htb, rfl⟩
        exact no_two_pair hta htb hnp.2.2.2.2.2.2.2.1
    · -- X = pairSet iA (prefE tX): everything < X is pairSet (a chain!), impossible!
      have sub_p : ∀ {u}, (∃ c t, c < T.numParts iA ∧ t ≤ (T.lowEx iA c).length ∧ u = mkExt (T.lowSet iA c t) (emptySet r)) ∨
          (∃ c sub, c < T.numParts iA ∧ sub ∈ sublists (T.hiEx iA c) ∧ u = mkExt (T.hiSet iA c sub) (fullSet r)) ∨
          (∃ t, t ≤ r ∧ u = mkExt (T.pairSet iA) (prefE t)) ∨
          (∃ S, S ∈ H ∧ u = mkExt (T.topGSet iA) S) →
          leSet u (mkExt (T.pairSet iA) (prefE tX)) →
          ∃ t, t ≤ r ∧ u = mkExt (T.pairSet iA) (prefE t) := by
        rintro u (⟨c, t, hc, _, rfl⟩ | ⟨c, sub, hc, hs, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨S, _, rfl⟩) hle
        · exact absurd hle (no_lt_low_pair hc)
        · exact absurd hle (no_lt_hi_other hc hs (Or.inr (Or.inl rfl)))
        · exact ⟨t, ht, rfl⟩
        · exact absurd (leSet_mkExt_iff.mp hle).1 T.topG_not_le_pair
      rcases sub_p hA' hnp.1.1 with ⟨ta, hta, rfl⟩
      rcases sub_p hB' hnp.2.1.1 with ⟨tb, htb, rfl⟩
      rcases prefE_chain ta tb hta htb with h | h
      · exact hnp.2.2.2.2.2.2.2.1.1 (leSet_mkExt_iff.mpr ⟨leSet_refl _, h⟩)
      · exact hnp.2.2.2.2.2.2.2.1.2 (leSet_mkExt_iff.mpr ⟨leSet_refl _, h⟩)
    · -- X = topGSet iA SX: everything < X is lowSet (any c) or topGSet (S ∈ H)!
      have sub_top : ∀ {u}, (∃ c t, c < T.numParts iA ∧ t ≤ (T.lowEx iA c).length ∧ u = mkExt (T.lowSet iA c t) (emptySet r)) ∨
          (∃ c sub, c < T.numParts iA ∧ sub ∈ sublists (T.hiEx iA c) ∧ u = mkExt (T.hiSet iA c sub) (fullSet r)) ∨
          (∃ t, t ≤ r ∧ u = mkExt (T.pairSet iA) (prefE t)) ∨
          (∃ S, S ∈ H ∧ u = mkExt (T.topGSet iA) S) →
          ltSet u (mkExt (T.topGSet iA) SX) →
          (∃ c t, c < T.numParts iA ∧ t ≤ (T.lowEx iA c).length ∧ u = mkExt (T.lowSet iA c t) (emptySet r)) ∨
          (∃ S, S ∈ H ∧ u = mkExt (T.topGSet iA) S) := by
        rintro u (⟨c, t, hc, ht, rfl⟩ | ⟨c, sub, hc, hs, rfl⟩ | ⟨t, _, rfl⟩ | ⟨S, hS, rfl⟩) hlt
        · exact Or.inl ⟨c, t, hc, ht, rfl⟩
        · exact absurd hlt.1 (no_lt_hi_other hc hs (Or.inr (Or.inr rfl)))
        · exact absurd (leSet_mkExt_iff.mp hlt.1).1 T.pair_not_le_topG
        · exact Or.inr ⟨S, hS, rfl⟩
      have sA := sub_top hA' hnp.1
      have sB := sub_top hB' hnp.2.1
      have sC := sub_top hC' hnp.2.2.1
      have no_mix : ∀ {c t S}, c < T.numParts iA →
          ¬ incSet (mkExt (T.lowSet iA c t) (emptySet r)) (mkExt (T.topGSet iA) S) :=
        fun hc hinc => hinc.1 (lt_low_topG hc)
      rcases sA with ⟨ca, ta, hca, _, rfl⟩ | ⟨SA, hSA, rfl⟩
      · rcases sB with ⟨cb, tb, hcb, _, rfl⟩ | ⟨SB, _, rfl⟩
        · rcases sC with ⟨cc, tc, hcc, _, rfl⟩ | ⟨SC, _, rfl⟩
          · -- a, b, c are all lowSet! Then Y must be > c = lowSet cc, so Y is hiSet cY (cY ≠ cc) or topGSet SY!
            rcases hY' with ⟨cY, tY, hcY, _, rfl⟩ | ⟨cY, sY, hcY, hsY, rfl⟩ | ⟨tY, _, rfl⟩ | ⟨SY, _, rfl⟩
            · have heq : cc = cY := T.low_le_low_eq_c hcc hcY (leSet_mkExt_iff.mp hnp.2.2.2.1.1).1
              subst heq; exact hnp.2.2.2.2.2.2.1.2 (lt_low_topG hcY)
            · have must_cY : ∀ {cx tx}, cx < T.numParts iA →
                  incSet (mkExt (T.lowSet iA cx tx) (emptySet r)) (mkExt (T.hiSet iA cY sY) (fullSet r)) →
                  cx = cY := fun {cx tx} hx hinc => by
                by_cases h : cx = cY; exact h
                exact absurd (leSet_mkExt_iff.mpr ⟨T.low_le_hi_of_ne hx hcY h, fun _ h' => by simp [emptySet] at h'⟩) hinc.1
              have ea := must_cY hca hnp.2.2.2.2.1
              have eb := must_cY hcb hnp.2.2.2.2.2.1
              rw [ea] at hnp; rw [eb] at hnp
              rcases T.low_chain_comp (i := iA) (c := cY) (t1 := ta) (t2 := tb) with h | h
              · exact hnp.2.2.2.2.2.2.2.1.1 (leSet_mkExt_iff.mpr ⟨h, fun _ h' => h'⟩)
              · exact hnp.2.2.2.2.2.2.2.1.2 (leSet_mkExt_iff.mpr ⟨h, fun _ h' => h'⟩)
            · exact absurd hnp.2.2.2.1.1 (no_lt_low_pair hcc)
            · exact hnp.2.2.2.2.1.1 (lt_low_topG hca)
          · exact absurd hnp.2.2.2.2.2.2.2.2.1 (no_mix hca)
        · exact absurd hnp.2.2.2.2.2.2.2.1 (no_mix hca)
      · rcases sB with ⟨cb, tb, hcb, _, rfl⟩ | ⟨SB, hSB, rfl⟩
        · exact absurd (incSet_symm hnp.2.2.2.2.2.2.2.1) (no_mix hcb)
        · rcases sC with ⟨cc, tc, hcc, _, rfl⟩ | ⟨SC, hSC, rfl⟩
          · exact absurd (incSet_symm hnp.2.2.2.2.2.2.2.2.1) (no_mix hcc)
          · -- a, b, c, X are all topGSet! Y must be > c = topGSet SC, so Y = topGSet SY!
            rcases hY' with ⟨cY, tY, hcY, _, rfl⟩ | ⟨cY, sY, hcY, hsY, rfl⟩ | ⟨tY, _, rfl⟩ | ⟨SY, hSY, rfl⟩
            · exact absurd (leSet_mkExt_iff.mp hnp.2.2.2.1.1).1 (T.topG_not_le_low hcY)
            · exact absurd (leSet_mkExt_iff.mp hnp.2.2.2.1.1).1 (T.topG_not_le_hi hcY hsY)
            · exact absurd (leSet_mkExt_iff.mp hnp.2.2.2.1.1).1 T.topG_not_le_pair
            · have liff : ∀ {S1 S2 : Fin r → Bool},
                  leSet (mkExt (T.topGSet iA) S1) (mkExt (T.topGSet iA) S2) ↔ leSet S1 S2 := by
                intro S1 S2; rw [leSet_mkExt_iff]
                exact ⟨fun h => h.2, fun h => ⟨leSet_refl _, h⟩⟩
              exact hHsat.1 SA SB SC SX SY hSA hSB hSC hSX hSY
                ⟨⟨liff.mp hnp.1.1, fun hh => hnp.1.2 (liff.mpr hh)⟩,
                 ⟨liff.mp hnp.2.1.1, fun hh => hnp.2.1.2 (liff.mpr hh)⟩,
                 ⟨liff.mp hnp.2.2.1.1, fun hh => hnp.2.2.1.2 (liff.mpr hh)⟩,
                 ⟨liff.mp hnp.2.2.2.1.1, fun hh => hnp.2.2.2.1.2 (liff.mpr hh)⟩,
                 ⟨fun hh => hnp.2.2.2.2.1.1 (liff.mpr hh), fun hh => hnp.2.2.2.2.1.2 (liff.mpr hh)⟩,
                 ⟨fun hh => hnp.2.2.2.2.2.1.1 (liff.mpr hh), fun hh => hnp.2.2.2.2.2.1.2 (liff.mpr hh)⟩,
                 ⟨fun hh => hnp.2.2.2.2.2.2.1.1 (liff.mpr hh), fun hh => hnp.2.2.2.2.2.2.1.2 (liff.mpr hh)⟩,
                 ⟨fun hh => hnp.2.2.2.2.2.2.2.1.1 (liff.mpr hh), fun hh => hnp.2.2.2.2.2.2.2.1.2 (liff.mpr hh)⟩,
                 ⟨fun hh => hnp.2.2.2.2.2.2.2.2.1.1 (liff.mpr hh), fun hh => hnp.2.2.2.2.2.2.2.2.1.2 (liff.mpr hh)⟩,
                 ⟨fun hh => hnp.2.2.2.2.2.2.2.2.2.1 (liff.mpr hh), fun hh => hnp.2.2.2.2.2.2.2.2.2.2 (liff.mpr hh)⟩⟩
  · -- Part 2: saturation of `extFamily T r H`
    intro Z hnot
    rcases hE0 with ⟨E0, hE0mem, hE0eq⟩
    rcases hE1 with ⟨E1, hE1mem, hE1eq⟩
    have mem_fi_to_fam : ∀ {i : Fin 3} {A : Fin (n0 + r) → Bool}, A ∈ extFiList T r H i → A ∈ extFamily T r H := by
      intro i A hm
      unfold extFamily; simp only [List.mem_append]
      cases i with | mk v hv => match v with
      | 0 => exact Or.inl (Or.inl (Or.inr hm))
      | 1 => exact Or.inl (Or.inr hm)
      | 2 => exact Or.inr hm
    have mem_low : ∀ {i c t}, c < T.numParts i → t ≤ (T.lowEx i c).length →
        mkExt (T.lowSet i c t) (emptySet r) ∈ extFamily T r H := fun {i c t} hc ht =>
      mem_fi_to_fam (by
        unfold extFiList extBaseList
        rw [List.mem_append, List.mem_flatten]
        exact Or.inr ⟨_, List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩,
          List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨t, List.mem_range.mpr (by omega), rfl⟩))⟩)
    have mem_hi : ∀ {i c sub}, c < T.numParts i → sub ∈ sublists (T.hiEx i c) →
        mkExt (T.hiSet i c sub) (fullSet r) ∈ extFamily T r H := fun {i c sub} hc hs =>
      mem_fi_to_fam (by
        unfold extFiList extBaseList
        rw [List.mem_append, List.mem_flatten]
        exact Or.inr ⟨_, List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩,
          List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨sub, hs, rfl⟩))⟩)
    have mem_pair : ∀ {i t}, t ≤ r → mkExt (T.pairSet i) (prefE t) ∈ extFamily T r H := fun {i t} ht =>
      mem_fi_to_fam (by
        unfold extFiList
        rw [List.mem_append, List.mem_append]
        exact Or.inl (Or.inl (List.mem_map.mpr ⟨t, List.mem_range.mpr (by omega), rfl⟩)))
    have mem_top : ∀ {i S}, S ∈ H → mkExt (T.topGSet i) S ∈ extFamily T r H := fun {i S} hS =>
      mem_fi_to_fam (by
        unfold extFiList
        rw [List.mem_append, List.mem_append]
        exact Or.inl (Or.inr (List.mem_map.mpr ⟨S, hS, rfl⟩)))
    let Z0 := proj0 Z
    let S := projE Z
    have hZ_eq : SetEq Z (mkExt Z0 S) := setEq_symm (mkExt_proj_eq Z)
    have hS_ne_0 : ¬ SetEq S (emptySet r) → ∃ e, S e = true := fun hne => by
      apply Classical.byContradiction; intro hno; apply hne
      intro e; cases h : S e; rfl; exact absurd ⟨e, h⟩ hno
    have hS_ne_1 : ¬ SetEq S (fullSet r) → ∃ e, S e = false := fun hne => by
      apply Classical.byContradiction; intro hno; apply hne
      intro e; cases h : S e; exact absurd ⟨e, h⟩ hno; rfl
    have ext_not_eq : ∀ {B}, B ∈ extFamily T r H → ¬ SetEq Z B := fun hB heq => hnot ⟨_, hB, heq⟩
    have mkExt_eq_Z_false : ∀ {A0 S'}, mkExt A0 S' ∈ extFamily T r H → SetEq Z0 A0 → SetEq S S' → False :=
      fun hM h0 hE => ext_not_eq hM (fun x => by
        rw [hZ_eq x]
        by_cases h : x.val < n0
        · simp [mkExt, h, h0 ⟨x.val, h⟩]
        · simp [mkExt, h, hE ⟨x.val - n0, by omega⟩])
    -- Split: is Z0 equivalent to some element of T.family?
    by_cases hZ0_in : ∃ B ∈ T.family, SetEq Z0 B
    · rcases hZ0_in with ⟨B, hBmem, hZ0B⟩
      -- Unified handler for Z0 ∈ Fi i (i = 0, 1, 2)!
      have handle_Fi : ∀ {i : Fin 3}, T.MemFi i B →
          ∃ a b c X Y, a ∈ (Z :: extFamily T r H) ∧ b ∈ (Z :: extFamily T r H) ∧
            c ∈ (Z :: extFamily T r H) ∧ X ∈ (Z :: extFamily T r H) ∧
            Y ∈ (Z :: extFamily T r H) ∧ isNPlus a b c X Y := by
        intro i hBi
        have h3 := T.numParts_ge3 i
        have hZ_congr : ∀ {A0 : Fin n0 → Bool}, SetEq Z0 A0 →
            ∀ {B0 : Fin n0 → Bool} {SB : Fin r → Bool},
              (leSet Z (mkExt B0 SB) ↔ leSet A0 B0 ∧ leSet S SB) ∧
              (leSet (mkExt B0 SB) Z ↔ leSet B0 A0 ∧ leSet SB S) := fun h0 => by
          have h : SetEq (mkExt Z0 S) (mkExt _ S) := fun x => by
            by_cases hx : x.val < n0
            · simp only [mkExt, hx, ↓reduceDIte]; exact h0 ⟨x.val, hx⟩
            · simp only [mkExt, hx, ↓reduceDIte]
          intro B0 SB
          constructor
          · rw [← leSet_mkExt_iff]
            constructor <;> intro hl x hx
            · exact hl x (by rw [hZ_eq x, h x]; exact hx)
            · exact hl x (by rw [← h x, ← hZ_eq x]; exact hx)
          · rw [← leSet_mkExt_iff]
            constructor <;> intro hl x hx
            · rw [← h x, ← hZ_eq x]; exact hl x hx
            · rw [hZ_eq x, h x]; exact hl x hx
        cases hBi with
        | low c t hc ht =>
          -- S ≠ emptySet r! Use a = Q_{i,0}, b = Z, c = L_{i,c'',0}, X = U_{i,c',[]}, Y = M_{i,E0}!
          have hSn0 : ¬ SetEq S (emptySet r) := fun h0 => mkExt_eq_Z_false (mem_low hc ht) hZ0B h0
          rcases hS_ne_0 hSn0 with ⟨e, hSe⟩
          rcases pick_two_other (T.numParts i) c h3 hc with ⟨c', c'', hc', hc'', hcc', hcc'', hc'c''⟩
          rcases T.core_clean i c' hc' with ⟨xc', hxc', _, _⟩
          rcases T.core_clean i c'' hc'' with ⟨xc'', hxc'', _, _⟩
          have hz := @hZ_congr _ hZ0B
          have hQ_lt_X' : ltSet (mkExt (T.pairSet i) (prefE 0)) (mkExt (T.hiSet i c' []) (fullSet r)) :=
            ltSet_of_le_witness (leSet_mkExt_iff.mpr ⟨T.pair_le_hi, fun _ h => by simp [prefE] at h⟩)
              ⟨xc''.val, by omega⟩ (by simp [mkExt, xc''.isLt, T.hi_mem_other_part hc'' hc' hc'c''.symm hxc''])
              (by simp [mkExt, xc''.isLt, ThreePart.pairSet, T.g_elem_ne_w (T.part_sub_g i c'' xc'' hc'' hxc'')])
          have hZ_lt_X : ltSet Z (mkExt (T.hiSet i c' []) (fullSet r)) := by
            refine ⟨hz.1.mpr ⟨T.low_le_hi_of_ne hc hc' hcc'.symm, fun _ _ => by simp [fullSet]⟩, fun hle => ?_⟩
            have h0 := (hz.2.mp hle).1 (T.w (cycNext i)) (by simp [ThreePart.hiSet])
            rw [T.low_not_w_ne hc (cycNext_ne i)] at h0; cases h0
          have hL_lt_X : ltSet (mkExt (T.lowSet i c'' 0) (emptySet r)) (mkExt (T.hiSet i c' []) (fullSet r)) :=
            ltSet_of_le_witness (leSet_mkExt_iff.mpr ⟨T.low_le_hi_of_ne hc'' hc' hc'c''.symm, fun _ h => by simp [emptySet] at h⟩)
              ⟨(T.w (cycNext i)).val, by omega⟩ (by simp [mkExt, (T.w (cycNext i)).isLt, ThreePart.hiSet])
              (by simp [mkExt, (T.w (cycNext i)).isLt, T.low_not_w_ne hc'' (cycNext_ne i)])
          have hL_lt_Y : ltSet (mkExt (T.lowSet i c'' 0) (emptySet r)) (mkExt (T.topGSet i) E0) :=
            ltSet_of_le_witness (leSet_mkExt_iff.mpr ⟨T.low_le_topG hc'', fun _ h => by simp [emptySet] at h⟩)
              ⟨xc'.val, by omega⟩ (by simp [mkExt, xc'.isLt, ThreePart.topGSet, T.part_sub_g i c' xc' hc' hxc'])
              (by simp [mkExt, xc'.isLt, ThreePart.lowSet, T.part_false_of_ne hc' hc'' hc'c'' hxc',
                        T.g_elem_ne_w (T.part_sub_g i c' xc' hc' hxc')])
          have hQ_inc_Y : incSet (mkExt (T.pairSet i) (prefE 0)) (mkExt (T.topGSet i) E0) :=
            ⟨fun hle => T.pair_not_le_topG (leSet_mkExt_iff.mp hle).1,
             fun hle => T.topG_not_le_pair (leSet_mkExt_iff.mp hle).1⟩
          have hZ_inc_Y : incSet Z (mkExt (T.topGSet i) E0) :=
            ⟨fun hle => by have := (hz.1.mp hle).2 e hSe; rw [hE0eq e] at this; simp [emptySet] at this,
             fun hle => T.topG_not_le_low hc (hz.2.mp hle).1⟩
          have hX_inc_Y : incSet (mkExt (T.hiSet i c' []) (fullSet r)) (mkExt (T.topGSet i) E0) :=
            ⟨fun hle => T.hi_not_le_topG (leSet_mkExt_iff.mp hle).1,
             fun hle => T.topG_not_le_hi hc' (ThreePart.nil_mem_sublists _) (leSet_mkExt_iff.mp hle).1⟩
          have hQ_inc_Z : incSet (mkExt (T.pairSet i) (prefE 0)) Z :=
            ⟨fun hle => T.pair_not_le_low hc (hz.2.mp hle).1,
             fun hle => T.low_not_le_pair hc (hz.1.mp hle).1⟩
          have hQ_inc_L : incSet (mkExt (T.pairSet i) (prefE 0)) (mkExt (T.lowSet i c'' 0) (emptySet r)) :=
            ⟨fun hle => T.pair_not_le_low hc'' (leSet_mkExt_iff.mp hle).1,
             fun hle => T.low_not_le_pair hc'' (leSet_mkExt_iff.mp hle).1⟩
          have hZ_inc_L : incSet Z (mkExt (T.lowSet i c'' 0) (emptySet r)) :=
            ⟨fun hle => hcc''.symm (T.low_le_low_eq_c hc hc'' (hz.1.mp hle).1),
             fun hle => hcc'' (T.low_le_low_eq_c hc'' hc (hz.2.mp hle).1)⟩
          exact ⟨mkExt (T.pairSet i) (prefE 0), Z, mkExt (T.lowSet i c'' 0) (emptySet r),
                 mkExt (T.hiSet i c' []) (fullSet r), mkExt (T.topGSet i) E0,
                 List.mem_cons_of_mem Z (mem_pair (Nat.zero_le _)),
                 List.mem_cons_self ..,
                 List.mem_cons_of_mem Z (mem_low hc'' (Nat.zero_le _)),
                 List.mem_cons_of_mem Z (mem_hi hc' (ThreePart.nil_mem_sublists _)),
                 List.mem_cons_of_mem Z (mem_top hE0mem),
                 ⟨hQ_lt_X', hZ_lt_X, hL_lt_X, hL_lt_Y, hQ_inc_Y, hZ_inc_Y, hX_inc_Y, hQ_inc_Z, hQ_inc_L, hZ_inc_L⟩⟩
        | hi c sub hc hs =>
          -- S ≠ fullSet r! Use a = L_{i,c',0}, b = L_{i,c'',0}, c = Q_{i,0}, X = Z, Y = Q_{i,r}!
          have hSn1 : ¬ SetEq S (fullSet r) := fun h1 => mkExt_eq_Z_false (mem_hi hc hs) hZ0B h1
          rcases hS_ne_1 hSn1 with ⟨e, hSe⟩
          rcases pick_two_other (T.numParts i) c h3 hc with ⟨c', c'', hc', hc'', hcc', hcc'', hc'c''⟩
          rcases T.core_clean i c' hc' with ⟨xc', hxc', _, _⟩
          rcases T.core_clean i c'' hc'' with ⟨xc'', hxc'', _, _⟩
          have hz := @hZ_congr _ hZ0B
          have hL_lt_Z : ∀ {cx}, cx < T.numParts i → cx ≠ c →
              ltSet (mkExt (T.lowSet i cx 0) (emptySet r)) Z := fun {cx} hcx hne => by
            refine ⟨hz.2.mpr ⟨T.low_le_hi_of_ne hcx hc hne, fun _ h => by simp [emptySet] at h⟩, fun hle => ?_⟩
            have := (hz.1.mp hle).1 (T.w (cycNext i)) (by simp [ThreePart.hiSet])
            rw [T.low_not_w_ne hcx (cycNext_ne i)] at this; cases this
          have hQ0_lt_Z : ltSet (mkExt (T.pairSet i) (prefE 0)) Z := by
            refine ⟨hz.2.mpr ⟨T.pair_le_hi, fun _ h => by simp [prefE] at h⟩, fun hle => ?_⟩
            have := (hz.1.mp hle).1 xc' (T.hi_mem_other_part hc' hc hcc' hxc')
            simp [ThreePart.pairSet, T.g_elem_ne_w (T.part_sub_g i c' xc' hc' hxc')] at this
          have hQ0_lt_Qr : ltSet (mkExt (T.pairSet i) (prefE 0)) (mkExt (T.pairSet i) (prefE r)) :=
            ltSet_of_le_witness (leSet_mkExt_iff.mpr ⟨leSet_refl _, fun _ h => by simp [prefE] at h⟩)
              ⟨n0 + e.val, Nat.add_lt_add_left e.isLt n0⟩
              (by simp only [mkExt, show ¬ (n0 + e.val < n0) by omega, ↓reduceDIte]
                  have heq : (⟨n0 + e.val - n0, by omega⟩ : Fin r) = e := Fin.ext (by dsimp only; omega)
                  rw [heq, prefE_full_eq e]; rfl)
              (by simp only [mkExt, show ¬ (n0 + e.val < n0) by omega, ↓reduceDIte, prefE]; simp)
          have hZ_inc_Qr : incSet Z (mkExt (T.pairSet i) (prefE r)) :=
            ⟨fun hle => T.hi_not_le_pair hc (hz.1.mp hle).1,
             fun hle => by have := (hz.2.mp hle).2 e (by simp [prefE, e.isLt]); rw [hSe] at this; cases this⟩
          have hL_inc_Qr : ∀ {cx}, cx < T.numParts i →
              incSet (mkExt (T.lowSet i cx 0) (emptySet r)) (mkExt (T.pairSet i) (prefE r)) := fun hcx =>
            ⟨fun hle => T.low_not_le_pair hcx (leSet_mkExt_iff.mp hle).1,
             fun hle => T.pair_not_le_low hcx (leSet_mkExt_iff.mp hle).1⟩
          have hL_inc_Q0 : ∀ {cx}, cx < T.numParts i →
              incSet (mkExt (T.lowSet i cx 0) (emptySet r)) (mkExt (T.pairSet i) (prefE 0)) := fun hcx =>
            ⟨fun hle => T.low_not_le_pair hcx (leSet_mkExt_iff.mp hle).1,
             fun hle => T.pair_not_le_low hcx (leSet_mkExt_iff.mp hle).1⟩
          have hL1_inc_L2 : incSet (mkExt (T.lowSet i c' 0) (emptySet r)) (mkExt (T.lowSet i c'' 0) (emptySet r)) :=
            ⟨fun hle => hc'c'' (T.low_le_low_eq_c hc' hc'' (leSet_mkExt_iff.mp hle).1),
             fun hle => hc'c''.symm (T.low_le_low_eq_c hc'' hc' (leSet_mkExt_iff.mp hle).1)⟩
          exact ⟨mkExt (T.lowSet i c' 0) (emptySet r), mkExt (T.lowSet i c'' 0) (emptySet r),
                 mkExt (T.pairSet i) (prefE 0), Z, mkExt (T.pairSet i) (prefE r),
                 List.mem_cons_of_mem Z (mem_low hc' (Nat.zero_le _)),
                 List.mem_cons_of_mem Z (mem_low hc'' (Nat.zero_le _)),
                 List.mem_cons_of_mem Z (mem_pair (Nat.zero_le _)),
                 List.mem_cons_self ..,
                 List.mem_cons_of_mem Z (mem_pair (Nat.le_refl _)),
                 ⟨hL_lt_Z hc' hcc', hL_lt_Z hc'' hcc'', hQ0_lt_Z, hQ0_lt_Qr,
                  hL_inc_Qr hc', hL_inc_Qr hc'', hZ_inc_Qr, hL1_inc_L2, hL_inc_Q0 hc', hL_inc_Q0 hc''⟩⟩
        | pair =>
          -- S ∉ {prefE t : t ≤ r}: pick t with S ⊥ prefE t!
          -- Witness: a = Q_{i,t}, b = Z, c = L_{i,0,0}, X = U_{i,1,[]}, Y = M_{i,E1}!
          have hS_not_pref : ∀ t, t ≤ r → ¬ SetEq S (prefE t) := fun t ht heq =>
            mkExt_eq_Z_false (mem_pair ht) hZ0B heq
          rcases prefE_not_mem_gives_inc hS_not_pref with ⟨t, ht, hSinc⟩
          rcases T.core_clean i 0 (by omega) with ⟨x0, hx0, _, _⟩
          rcases T.core_clean i 1 (by omega) with ⟨x1, hx1, _, _⟩
          have hz := @hZ_congr _ hZ0B
          have hQ_lt_X : ltSet (mkExt (T.pairSet i) (prefE t)) (mkExt (T.hiSet i 1 []) (fullSet r)) :=
            ltSet_of_le_witness (leSet_mkExt_iff.mpr ⟨T.pair_le_hi, fun _ _ => by simp [fullSet]⟩)
              ⟨x0.val, by omega⟩ (by simp [mkExt, x0.isLt, T.hi_mem_other_part (c1 := 0) (c2 := 1) (by omega) (by omega) (by decide) hx0])
              (by simp [mkExt, x0.isLt, ThreePart.pairSet, T.g_elem_ne_w (T.part_sub_g i 0 x0 (by omega) hx0)])
          have hZ_lt_X : ltSet Z (mkExt (T.hiSet i 1 []) (fullSet r)) := by
            refine ⟨hz.1.mpr ⟨T.pair_le_hi, fun _ _ => by simp [fullSet]⟩, fun hle => ?_⟩
            have := (hz.2.mp hle).1 x0 (T.hi_mem_other_part (by omega) (by omega) (by decide) hx0)
            simp [ThreePart.pairSet, T.g_elem_ne_w (T.part_sub_g i 0 x0 (by omega) hx0)] at this
          have hL0_lt_X : ltSet (mkExt (T.lowSet i 0 0) (emptySet r)) (mkExt (T.hiSet i 1 []) (fullSet r)) :=
            ltSet_of_le_witness (leSet_mkExt_iff.mpr ⟨T.low_le_hi_of_ne (by omega) (by omega) (by decide), fun _ h => by simp [emptySet] at h⟩)
              ⟨(T.w (cycNext i)).val, by omega⟩ (by simp [mkExt, (T.w (cycNext i)).isLt, ThreePart.hiSet])
              (by simp [mkExt, (T.w (cycNext i)).isLt, T.low_not_w_ne (c := 0) (t := 0) (by omega) (cycNext_ne i)])
          have hL0_lt_Y : ltSet (mkExt (T.lowSet i 0 0) (emptySet r)) (mkExt (T.topGSet i) E1) :=
            ltSet_of_le_witness (leSet_mkExt_iff.mpr ⟨T.low_le_topG (by omega), fun _ h => by simp [emptySet] at h⟩)
              ⟨x1.val, by omega⟩ (by simp [mkExt, x1.isLt, ThreePart.topGSet, T.part_sub_g i 1 x1 (by omega) hx1])
              (by simp [mkExt, x1.isLt, ThreePart.lowSet, T.part_false_of_ne (c1 := 1) (c2 := 0) (by omega) (by omega) (by decide) hx1,
                        T.g_elem_ne_w (T.part_sub_g i 1 x1 (by omega) hx1)])
          have hQ_inc_Y : incSet (mkExt (T.pairSet i) (prefE t)) (mkExt (T.topGSet i) E1) :=
            ⟨fun hle => T.pair_not_le_topG (leSet_mkExt_iff.mp hle).1,
             fun hle => T.topG_not_le_pair (leSet_mkExt_iff.mp hle).1⟩
          have hZ_inc_Y : incSet Z (mkExt (T.topGSet i) E1) :=
            ⟨fun hle => T.pair_not_le_topG (hz.1.mp hle).1,
             fun hle => T.topG_not_le_pair (hz.2.mp hle).1⟩
          have hX_inc_Y : incSet (mkExt (T.hiSet i 1 []) (fullSet r)) (mkExt (T.topGSet i) E1) :=
            ⟨fun hle => T.hi_not_le_topG (leSet_mkExt_iff.mp hle).1,
             fun hle => T.topG_not_le_hi (by omega) (ThreePart.nil_mem_sublists _) (leSet_mkExt_iff.mp hle).1⟩
          have hQ_inc_Z : incSet (mkExt (T.pairSet i) (prefE t)) Z :=
            ⟨fun hle => hSinc.2 (hz.2.mp hle).2, fun hle => hSinc.1 (hz.1.mp hle).2⟩
          have hQ_inc_L : incSet (mkExt (T.pairSet i) (prefE t)) (mkExt (T.lowSet i 0 0) (emptySet r)) :=
            ⟨fun hle => T.pair_not_le_low (by omega) (leSet_mkExt_iff.mp hle).1,
             fun hle => T.low_not_le_pair (by omega) (leSet_mkExt_iff.mp hle).1⟩
          have hZ_inc_L : incSet Z (mkExt (T.lowSet i 0 0) (emptySet r)) :=
            ⟨fun hle => T.pair_not_le_low (by omega) (hz.1.mp hle).1,
             fun hle => T.low_not_le_pair (by omega) (hz.2.mp hle).1⟩
          exact ⟨mkExt (T.pairSet i) (prefE t), Z, mkExt (T.lowSet i 0 0) (emptySet r),
                 mkExt (T.hiSet i 1 []) (fullSet r), mkExt (T.topGSet i) E1,
                 List.mem_cons_of_mem Z (mem_pair ht),
                 List.mem_cons_self ..,
                 List.mem_cons_of_mem Z (mem_low (by omega) (Nat.zero_le _)),
                 List.mem_cons_of_mem Z (mem_hi (by omega) (ThreePart.nil_mem_sublists _)),
                 List.mem_cons_of_mem Z (mem_top hE1mem),
                 ⟨hQ_lt_X, hZ_lt_X, hL0_lt_X, hL0_lt_Y, hQ_inc_Y, hZ_inc_Y, hX_inc_Y, hQ_inc_Z, hQ_inc_L, hZ_inc_L⟩⟩
        | topG =>
          -- S ∉ H: lift N+ from H!
          have hS_not_H : ¬ ∃ S' ∈ H, SetEq S S' := fun ⟨S', hS', heq⟩ =>
            mkExt_eq_Z_false (mem_top hS') hZ0B heq
          rcases hHsat.2 S hS_not_H with ⟨a, b, c, X, Y, ha, hb, hc, hX, hY, hnp⟩
          let lf : (Fin r → Bool) → (Fin (n0 + r) → Bool) :=
            haveI := Classical.propDecidable
            fun u => if u = S then Z else mkExt (T.topGSet i) u
          have lf_eq : ∀ u, SetEq (lf u) (mkExt (T.topGSet i) u) := fun u => by
            simp only [lf]; split
            · rename_i heq; subst heq; exact setEq_trans hZ_eq (fun x => by
                by_cases hx : x.val < n0
                · simp only [mkExt, hx, ↓reduceDIte]; exact hZ0B ⟨x.val, hx⟩
                · simp only [mkExt, hx, ↓reduceDIte])
            · exact setEq_refl _
          have lf_mem : ∀ {u}, u ∈ (S :: H) → lf u ∈ (Z :: extFamily T r H) := fun hu => by
            cases List.mem_cons.mp hu with
            | inl h => subst h; simp only [lf, ↓reduceIte]; exact List.mem_cons_self ..
            | inr h =>
              simp only [lf]; split
              · exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem Z (mem_top h)
          have liff : ∀ {u v : Fin r → Bool},
              leSet (mkExt (T.topGSet i) u) (mkExt (T.topGSet i) v) ↔ leSet u v := by
            intro u v; rw [leSet_mkExt_iff]; exact ⟨fun h => h.2, fun h => ⟨leSet_refl _, h⟩⟩
          have hnp_ext : isNPlus (mkExt (T.topGSet i) a) (mkExt (T.topGSet i) b)
              (mkExt (T.topGSet i) c) (mkExt (T.topGSet i) X) (mkExt (T.topGSet i) Y) :=
            ⟨⟨liff.mpr hnp.1.1, fun hh => hnp.1.2 (liff.mp hh)⟩,
             ⟨liff.mpr hnp.2.1.1, fun hh => hnp.2.1.2 (liff.mp hh)⟩,
             ⟨liff.mpr hnp.2.2.1.1, fun hh => hnp.2.2.1.2 (liff.mp hh)⟩,
             ⟨liff.mpr hnp.2.2.2.1.1, fun hh => hnp.2.2.2.1.2 (liff.mp hh)⟩,
             ⟨fun hh => hnp.2.2.2.2.1.1 (liff.mp hh), fun hh => hnp.2.2.2.2.1.2 (liff.mp hh)⟩,
             ⟨fun hh => hnp.2.2.2.2.2.1.1 (liff.mp hh), fun hh => hnp.2.2.2.2.2.1.2 (liff.mp hh)⟩,
             ⟨fun hh => hnp.2.2.2.2.2.2.1.1 (liff.mp hh), fun hh => hnp.2.2.2.2.2.2.1.2 (liff.mp hh)⟩,
             ⟨fun hh => hnp.2.2.2.2.2.2.2.1.1 (liff.mp hh), fun hh => hnp.2.2.2.2.2.2.2.1.2 (liff.mp hh)⟩,
             ⟨fun hh => hnp.2.2.2.2.2.2.2.2.1.1 (liff.mp hh), fun hh => hnp.2.2.2.2.2.2.2.2.1.2 (liff.mp hh)⟩,
             ⟨fun hh => hnp.2.2.2.2.2.2.2.2.2.1 (liff.mp hh), fun hh => hnp.2.2.2.2.2.2.2.2.2.2 (liff.mp hh)⟩⟩
          exact ⟨lf a, lf b, lf c, lf X, lf Y,
            lf_mem ha, lf_mem hb, lf_mem hc, lf_mem hX, lf_mem hY,
            isNPlus_congr (setEq_symm (lf_eq a)) (setEq_symm (lf_eq b)) (setEq_symm (lf_eq c))
              (setEq_symm (lf_eq X)) (setEq_symm (lf_eq Y)) hnp_ext⟩
      rcases T.mem_family_iff.mp hBmem with rfl | rfl | h0 | h1 | h2
      · -- Case Z0 = emptySet n0: S ≠ emptySet r!
        -- Witness: a = L_{0,0,0}, b = L_{0,1,0}, c = Z, X = U_{0,2,[]} ∪ E, Y = Q_{1,r}!
        have hSn0 : ¬ SetEq S (emptySet r) := fun h0 => by
          apply ext_not_eq (show emptySet (n0 + r) ∈ extFamily T r H by unfold extFamily; simp)
          intro x; rw [hZ_eq x]
          by_cases h : x.val < n0
          · simp only [mkExt, h, ↓reduceDIte, emptySet]; exact hZ0B ⟨x.val, h⟩
          · simp only [mkExt, h, ↓reduceDIte, emptySet]; exact h0 ⟨x.val - n0, by omega⟩
        rcases hS_ne_0 hSn0 with ⟨e, hSe⟩
        have h3 := T.numParts_ge3 0
        rcases T.core_clean 0 0 (by omega) with ⟨x0, hx0, _, _⟩
        rcases T.core_clean 0 1 (by omega) with ⟨x1, hx1, _, _⟩
        have hZ_e : Z ⟨n0 + e.val, by omega⟩ = true := by
          rw [hZ_eq]; simp only [mkExt, show ¬ (n0 + e.val < n0) by omega, ↓reduceDIte]
          rw [show (⟨n0 + e.val - n0, _⟩ : Fin r) = e from Fin.ext (by dsimp only; omega)]; exact hSe
        have hZ_no_g0 : ∀ (y : Fin n0), Z ⟨y.val, by omega⟩ = false := fun y => by
          rw [hZ_eq]; simp [mkExt, y.isLt, hZ0B y, emptySet]
        have hZ_le_E : ∀ {B0 S'}, SetEq S' (fullSet r) → leSet Z (mkExt B0 S') := fun hS' x hx => by
          rw [hZ_eq x] at hx
          by_cases h : x.val < n0
          · simp only [mkExt, h, ↓reduceDIte] at hx; rw [hZ0B] at hx; simp [emptySet] at hx
          · simp only [mkExt, h, ↓reduceDIte]; rw [hS']; rfl
        have hZ_lt_X : ltSet Z (mkExt (T.hiSet 0 2 []) (fullSet r)) :=
          ltSet_of_le_witness (hZ_le_E (setEq_refl _)) ⟨(T.w 0).val, by omega⟩
            (by simp [mkExt, (T.w 0).isLt, ThreePart.hiSet]) (hZ_no_g0 (T.w 0))
        have hZ_lt_Y : ltSet Z (mkExt (T.pairSet 1) (prefE r)) :=
          ltSet_of_le_witness (hZ_le_E prefE_full_eq) ⟨(T.w 1).val, by omega⟩
            (by simp [mkExt, (T.w 1).isLt, ThreePart.pairSet]) (hZ_no_g0 (T.w 1))
        have hL0_lt_X : ltSet (mkExt (T.lowSet 0 0 0) (emptySet r)) (mkExt (T.hiSet 0 2 []) (fullSet r)) :=
          ltSet_of_le_witness (leSet_mkExt_iff.mpr ⟨T.low_le_hi_of_ne (by omega) (by omega) (by decide), fun _ h => by simp [emptySet] at h⟩)
            ⟨(T.w 1).val, by omega⟩ (by simp [mkExt, (T.w 1).isLt, ThreePart.hiSet, cycNext])
            (by simp [mkExt, (T.w 1).isLt, T.low_not_w_ne (i := 0) (c := 0) (t := 0) (by omega) (by decide : (1 : Fin 3) ≠ 0)])
        have hL1_lt_X : ltSet (mkExt (T.lowSet 0 1 0) (emptySet r)) (mkExt (T.hiSet 0 2 []) (fullSet r)) :=
          ltSet_of_le_witness (leSet_mkExt_iff.mpr ⟨T.low_le_hi_of_ne (by omega) (by omega) (by decide), fun _ h => by simp [emptySet] at h⟩)
            ⟨(T.w 1).val, by omega⟩ (by simp [mkExt, (T.w 1).isLt, ThreePart.hiSet, cycNext])
            (by simp [mkExt, (T.w 1).isLt, T.low_not_w_ne (i := 0) (c := 1) (t := 0) (by omega) (by decide : (1 : Fin 3) ≠ 0)])
        have cross_inc_e : ∀ {i j : Fin 3} {A0 B0 : Fin n0 → Bool} {SA SB : Fin r → Bool}, i ≠ j → T.MemFi i A0 → T.MemFi j B0 →
            incSet (mkExt A0 SA) (mkExt B0 SB) := fun hij hAi hBj =>
          ⟨fun hle => (T.cross_inc hij hAi hBj).1 (leSet_mkExt_iff.mp hle).1,
           fun hle => (T.cross_inc hij hAi hBj).2 (leSet_mkExt_iff.mp hle).1⟩
        have hL_inc_Z : ∀ {c}, c < T.numParts 0 → incSet (mkExt (T.lowSet 0 c 0) (emptySet r)) Z := fun {c} _ =>
          incSet_of_witness ⟨(T.w 0).val, by omega⟩ (by simp [mkExt, (T.w 0).isLt, T.low_mem_wi 0 c 0]) (hZ_no_g0 (T.w 0))
            ⟨n0 + e.val, by omega⟩ hZ_e (by simp [mkExt, show ¬ (n0 + e.val < n0) by omega, emptySet])
        have hL0_inc_L1 : incSet (mkExt (T.lowSet 0 0 0) (emptySet r)) (mkExt (T.lowSet 0 1 0) (emptySet r)) :=
          incSet_of_witness ⟨x0.val, by omega⟩ (by simp [mkExt, x0.isLt, ThreePart.lowSet, hx0])
            (by simp [mkExt, x0.isLt, ThreePart.lowSet, T.part_false_of_ne (c1 := 0) (c2 := 1) (by omega) (by omega) (by decide) hx0,
                      T.g_elem_ne_w (T.part_sub_g 0 0 x0 (by omega) hx0)])
            ⟨x1.val, by omega⟩ (by simp [mkExt, x1.isLt, ThreePart.lowSet, hx1])
            (by simp [mkExt, x1.isLt, ThreePart.lowSet, T.part_false_of_ne (c1 := 1) (c2 := 0) (by omega) (by omega) (by decide) hx1,
                      T.g_elem_ne_w (T.part_sub_g 0 1 x1 (by omega) hx1)])
        exact ⟨mkExt (T.lowSet 0 0 0) (emptySet r), mkExt (T.lowSet 0 1 0) (emptySet r),
               Z, mkExt (T.hiSet 0 2 []) (fullSet r), mkExt (T.pairSet 1) (prefE r),
               List.mem_cons_of_mem Z (mem_low (by omega) (Nat.zero_le _)),
               List.mem_cons_of_mem Z (mem_low (by omega) (Nat.zero_le _)),
               List.mem_cons_self ..,
               List.mem_cons_of_mem Z (mem_hi (by omega) (ThreePart.nil_mem_sublists _)),
               List.mem_cons_of_mem Z (mem_pair (Nat.le_refl _)),
               ⟨hL0_lt_X, hL1_lt_X, hZ_lt_X, hZ_lt_Y,
                cross_inc_e (by decide) (ThreePart.MemFi.low 0 0 (by omega) (Nat.zero_le _)) ThreePart.MemFi.pair,
                cross_inc_e (by decide) (ThreePart.MemFi.low 1 0 (by omega) (Nat.zero_le _)) ThreePart.MemFi.pair,
                cross_inc_e (by decide) (ThreePart.MemFi.hi 2 [] (by omega) (ThreePart.nil_mem_sublists _)) ThreePart.MemFi.pair,
                hL0_inc_L1, hL_inc_Z (by omega), hL_inc_Z (by omega)⟩⟩
      · -- Case Z0 = fullSet n0: S ≠ fullSet r!
        -- Use a = L_{1,0,0}, b = L_{1,1,0}, c = L_{0,0,0}, X = Z, Y = M_{0, E1}!
        have hSn1 : ¬ SetEq S (fullSet r) := fun h1 => by
          apply ext_not_eq (show fullSet (n0 + r) ∈ extFamily T r H by unfold extFamily; simp)
          intro x; rw [hZ_eq x]
          by_cases h : x.val < n0
          · simp only [mkExt, h, ↓reduceDIte, fullSet]; exact hZ0B ⟨x.val, h⟩
          · simp only [mkExt, h, ↓reduceDIte, fullSet]; exact h1 ⟨x.val - n0, by omega⟩
        rcases hS_ne_1 hSn1 with ⟨e, hSe⟩
        have h3_0 := T.numParts_ge3 0; have h3_1 := T.numParts_ge3 1
        rcases T.core_clean 1 0 (by omega) with ⟨x0, hx0, _, _⟩
        rcases T.core_clean 1 1 (by omega) with ⟨x1, hx1, _, _⟩
        rcases T.core_clean 0 1 (by omega) with ⟨y1, hy1, _, _⟩
        have hL_lt_Z : ∀ {i c}, c < T.numParts i → ltSet (mkExt (T.lowSet i c 0) (emptySet r)) Z := fun {i c} hc =>
          ltSet_of_le_witness (fun x hx => by
            rw [hZ_eq x]
            by_cases h : x.val < n0
            · simp only [mkExt, h, ↓reduceDIte]; rw [hZ0B]; rfl
            · simp [mkExt, h, emptySet] at hx)
            ⟨(T.w (cycNext i)).val, by omega⟩
            (by rw [hZ_eq]; simp only [mkExt, (T.w (cycNext i)).isLt, ↓reduceDIte]; rw [hZ0B]; rfl)
            (by simp [mkExt, (T.w (cycNext i)).isLt, T.low_not_w_ne hc (cycNext_ne i)])
        have hL0_lt_M : ltSet (mkExt (T.lowSet 0 0 0) (emptySet r)) (mkExt (T.topGSet 0) E1) :=
          ltSet_of_le_witness (leSet_mkExt_iff.mpr ⟨T.low_le_topG (by omega), fun _ h => by simp [emptySet] at h⟩)
            ⟨y1.val, by omega⟩
            (by simp [mkExt, y1.isLt, ThreePart.topGSet, T.part_sub_g 0 1 y1 (by omega) hy1])
            (by simp [mkExt, y1.isLt, ThreePart.lowSet,
                      T.part_false_of_ne (c1 := 1) (c2 := 0) (by omega) (by omega) (by decide) hy1,
                      T.g_elem_ne_w (T.part_sub_g 0 1 y1 (by omega) hy1)])
        have hZ_inc_M : incSet Z (mkExt (T.topGSet 0) E1) :=
          incSet_of_witness ⟨(T.w 1).val, by omega⟩
            (by rw [hZ_eq]; simp only [mkExt, (T.w 1).isLt, ↓reduceDIte]; rw [hZ0B]; rfl)
            (by simp [mkExt, (T.w 1).isLt, ThreePart.topGSet, T.g_disj_w, T.w_ne (by decide : (1 : Fin 3) ≠ 0)])
            ⟨n0 + e.val, by omega⟩
            (by simp only [mkExt, show ¬ (n0 + e.val < n0) by omega, ↓reduceDIte]
                have hidx : (⟨n0 + e.val - n0, by omega⟩ : Fin r) = e := Fin.ext (by dsimp only; omega)
                rw [hidx, hE1eq e]; rfl)
            (by rw [hZ_eq]; simp only [mkExt, show ¬ (n0 + e.val < n0) by omega, ↓reduceDIte]
                have hidx : (⟨n0 + e.val - n0, by omega⟩ : Fin r) = e := Fin.ext (by dsimp only; omega)
                rw [hidx]; exact hSe)
        have hA_inc_B : incSet (mkExt (T.lowSet 1 0 0) (emptySet r)) (mkExt (T.lowSet 1 1 0) (emptySet r)) :=
          incSet_of_witness ⟨x0.val, by omega⟩ (by simp [mkExt, x0.isLt, ThreePart.lowSet, hx0])
            (by simp [mkExt, x0.isLt, ThreePart.lowSet, T.part_false_of_ne (c1 := 0) (c2 := 1) (by omega) (by omega) (by decide) hx0,
                      T.g_elem_ne_w (T.part_sub_g 1 0 x0 (by omega) hx0)])
            ⟨x1.val, by omega⟩ (by simp [mkExt, x1.isLt, ThreePart.lowSet, hx1])
            (by simp [mkExt, x1.isLt, ThreePart.lowSet, T.part_false_of_ne (c1 := 1) (c2 := 0) (by omega) (by omega) (by decide) hx1,
                      T.g_elem_ne_w (T.part_sub_g 1 1 x1 (by omega) hx1)])
        have cross_inc_e : ∀ {i j : Fin 3} {A0 B0 : Fin n0 → Bool} {SA SB : Fin r → Bool}, i ≠ j → T.MemFi i A0 → T.MemFi j B0 →
            incSet (mkExt A0 SA) (mkExt B0 SB) := fun hij hAi hBj =>
          ⟨fun hle => (T.cross_inc hij hAi hBj).1 (leSet_mkExt_iff.mp hle).1,
           fun hle => (T.cross_inc hij hAi hBj).2 (leSet_mkExt_iff.mp hle).1⟩
        exact ⟨mkExt (T.lowSet 1 0 0) (emptySet r), mkExt (T.lowSet 1 1 0) (emptySet r),
               mkExt (T.lowSet 0 0 0) (emptySet r), Z, mkExt (T.topGSet 0) E1,
               List.mem_cons_of_mem Z (mem_low (by omega) (Nat.zero_le _)),
               List.mem_cons_of_mem Z (mem_low (by omega) (Nat.zero_le _)),
               List.mem_cons_of_mem Z (mem_low (by omega) (Nat.zero_le _)),
               List.mem_cons_self ..,
               List.mem_cons_of_mem Z (mem_top hE1mem),
               ⟨hL_lt_Z (by omega), hL_lt_Z (by omega), hL_lt_Z (by omega), hL0_lt_M,
                cross_inc_e (by decide) (ThreePart.MemFi.low 0 0 (by omega) (Nat.zero_le _)) ThreePart.MemFi.topG,
                cross_inc_e (by decide) (ThreePart.MemFi.low 1 0 (by omega) (Nat.zero_le _)) ThreePart.MemFi.topG,
                hZ_inc_M, hA_inc_B,
                cross_inc_e (by decide) (ThreePart.MemFi.low 0 0 (by omega) (Nat.zero_le _)) (ThreePart.MemFi.low 0 0 (by omega) (Nat.zero_le _)),
                cross_inc_e (by decide) (ThreePart.MemFi.low 1 0 (by omega) (Nat.zero_le _)) (ThreePart.MemFi.low 0 0 (by omega) (Nat.zero_le _))⟩⟩
      · -- Z0 ∈ Fi 0
        exact handle_Fi h0
      · exact handle_Fi h1
      · exact handle_Fi h2
    · -- Case 2: Z0 is not equivalent to any element of T.family! Lift PolarSat!
      rcases T.family_nplus_saturated_polar hZ0_in with ⟨a0, b0, c0, X0, Y0, ha, hb, hc, hX, hY, hnp⟩
      have mkL_mem : ∀ {u}, T.LowMem Z0 u →
          ∃ u', u' ∈ (Z :: extFamily T r H) ∧ SetEq (proj0 u') u ∧ (u = Z0 → u' = Z) ∧
                (u ≠ Z0 → SetEq (projE u') (emptySet r)) := fun {u} hu => by
        by_cases heq : u = Z0
        · subst heq; exact ⟨Z, List.mem_cons_self .., setEq_refl _, fun _ => rfl, fun h => absurd rfl h⟩
        · rcases hu with h | ⟨i, ⟨c, t, hc, ht, rfl⟩ | rfl⟩
          · exact absurd h heq
          · exact ⟨mkExt (T.lowSet i c t) (emptySet r), List.mem_cons_of_mem Z (mem_low hc ht),
                   proj0_mkExt _ _, fun h => absurd h heq, fun _ => projE_mkExt _ _⟩
          · exact ⟨mkExt (T.pairSet i) (prefE 0), List.mem_cons_of_mem Z (mem_pair (Nat.zero_le _)),
                   proj0_mkExt _ _, fun h => absurd h heq, fun _ => setEq_trans (projE_mkExt _ _) prefE_zero_eq⟩
      have mkH_mem : ∀ {u}, T.HiMem Z0 u →
          ∃ u', u' ∈ (Z :: extFamily T r H) ∧ SetEq (proj0 u') u ∧ (u = Z0 → u' = Z) ∧
                (u ≠ Z0 → SetEq (projE u') (fullSet r)) := fun {u} hu => by
        by_cases heq : u = Z0
        · subst heq; exact ⟨Z, List.mem_cons_self .., setEq_refl _, fun _ => rfl, fun h => absurd rfl h⟩
        · rcases hu with h | ⟨i, ⟨c, sub, hc, hs, rfl⟩ | rfl⟩
          · exact absurd h heq
          · exact ⟨mkExt (T.hiSet i c sub) (fullSet r), List.mem_cons_of_mem Z (mem_hi hc hs),
                   proj0_mkExt _ _, fun h => absurd h heq, fun _ => projE_mkExt _ _⟩
          · exact ⟨mkExt (T.topGSet i) E1, List.mem_cons_of_mem Z (mem_top hE1mem),
                   proj0_mkExt _ _, fun h => absurd h heq, fun _ => setEq_trans (projE_mkExt _ _) hE1eq⟩
      rcases mkL_mem ha with ⟨a, ma, ea0, _, eaE⟩
      rcases mkL_mem hb with ⟨b, mb, eb0, _, ebE⟩
      rcases mkL_mem hc with ⟨c, mc, ec0, _, ecE⟩
      rcases mkH_mem hX with ⟨X, mX, eX0, _, eXE⟩
      rcases mkH_mem hY with ⟨Y, mY, eY0, _, eYE⟩
      have le_congr0 : ∀ {u v : Fin (n0 + r) → Bool} {u0 v0 : Fin n0 → Bool}, SetEq (proj0 u) u0 → SetEq (proj0 v) v0 →
          (leSet (proj0 u) (proj0 v) ↔ leSet u0 v0) := by
        intro u v u0 v0 eu ev; constructor <;> intro h x hx
        · rw [← ev x]; exact h x (by rw [eu x]; exact hx)
        · rw [ev x]; exact h x (by rw [← eu x]; exact hx)
      have lt_lift : ∀ {u v : Fin (n0 + r) → Bool} {u0 v0 : Fin n0 → Bool}, SetEq (proj0 u) u0 → SetEq (proj0 v) v0 →
          (u0 = Z0 → v0 ≠ Z0 → SetEq (projE v) (fullSet r)) →
          (u0 ≠ Z0 → SetEq (projE u) (emptySet r)) →
          ltSet u0 v0 → ltSet u v := by
        intro u v u0 v0 eu ev hE1' hE0' hlt
        refine ⟨leSet_ext_iff.mpr ⟨(le_congr0 eu ev).mpr hlt.1, fun t ht => ?_⟩,
                fun hle => hlt.2 ((le_congr0 ev eu).mp (leSet_ext_iff.mp hle).1)⟩
        by_cases hu : u0 = Z0
        · by_cases hv : v0 = Z0
          · subst hu; subst hv; exact absurd (leSet_refl _) hlt.2
          · rw [hE1' hu hv t]; rfl
        · rw [hE0' hu t] at ht; simp [emptySet] at ht
      have inc_lift : ∀ {u v : Fin (n0 + r) → Bool} {u0 v0 : Fin n0 → Bool}, SetEq (proj0 u) u0 → SetEq (proj0 v) v0 →
          incSet u0 v0 → incSet u v := fun eu ev hinc =>
        incSet_of_proj0_inc ⟨fun h => hinc.1 ((le_congr0 eu ev).mp h), fun h => hinc.2 ((le_congr0 ev eu).mp h)⟩
      exact ⟨a, b, c, X, Y, ma, mb, mc, mX, mY,
        ⟨lt_lift ea0 eX0 (fun _ hv => eXE hv) eaE hnp.1,
         lt_lift eb0 eX0 (fun _ hv => eXE hv) ebE hnp.2.1,
         lt_lift ec0 eX0 (fun _ hv => eXE hv) ecE hnp.2.2.1,
         lt_lift ec0 eY0 (fun _ hv => eYE hv) ecE hnp.2.2.2.1,
         inc_lift ea0 eY0 hnp.2.2.2.2.1,
         inc_lift eb0 eY0 hnp.2.2.2.2.2.1,
         inc_lift eX0 eY0 hnp.2.2.2.2.2.2.1,
         inc_lift ea0 eb0 hnp.2.2.2.2.2.2.2.1,
         inc_lift ea0 ec0 hnp.2.2.2.2.2.2.2.2.1,
         inc_lift eb0 ec0 hnp.2.2.2.2.2.2.2.2.2⟩⟩

end NPlusSat

/-! ## Section 8: Main Theorems `nplus_sat_11sqrt` and `nplus_sat_limsup_11` -/

namespace NPlusSat

theorem nplus_sat_11sqrt (n : Nat) (hn : 12 ≤ n) :
    ∃ F : List (Fin n → Bool),
      isNPlusFree F ∧
      isNPlusSaturated F ∧
      F.length ≤ 11 * Nat.sqrt (n - 3) + 200 * Nat.sqrt (Nat.sqrt (n - 3)) + 10 := by
  have hmain : ∀ n : Nat, 12 ≤ n →
      ∃ F : List (Fin n → Bool),
        isNPlusFree F ∧ isNPlusSaturated F ∧
        F.length ≤ 11 * Nat.sqrt (n - 3) + 200 * Nat.sqrt (Nat.sqrt (n - 3)) + 10 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      let m := n - 3
      let k := Nat.sqrt m
      let sk := Nat.sqrt k
      let ssk := Nat.sqrt sk
      have hk_sq : k * k ≤ m := Nat.sqrt_le m
      have hlt_sq : m < (k + 1) * (k + 1) := Nat.lt_succ_sqrt m
      have hk3 : 3 ≤ k := by
        by_cases h : 3 ≤ k; exact h
        have hle3 : k + 1 ≤ 3 := by omega
        have : (k + 1) * (k + 1) ≤ 3 * 3 := Nat.mul_le_mul hle3 hle3
        omega
      by_cases hsmall : k ≤ 1911
      · rcases nplus_sat_upper n hn with ⟨F, hfree, hsat, h2F, _, _, _⟩
        have h9k : 9 * k ≤ 400 * sk := by
          by_cases hsk43 : sk ≤ 42
          · have hklt : k < (sk + 1) * (sk + 1) := Nat.lt_succ_sqrt k
            have h1 : (sk + 1) * (sk + 1) = sk * sk + 2 * sk + 1 := by
              rw [Nat.succ_mul, Nat.mul_succ]; omega
            have h2 : 9 * k ≤ 9 * (sk * sk) + 18 * sk := by omega
            have h3 : 9 * sk ≤ 378 := by omega
            have h4 : 9 * (sk * sk) ≤ 378 * sk := by
              calc 9 * (sk * sk) = (9 * sk) * sk := (Nat.mul_assoc 9 sk sk).symm
                _ ≤ 378 * sk := Nat.mul_le_mul_right sk h3
            omega
          · have hsk_ge : 43 ≤ sk := by omega
            have h43 : 43 * 400 = 17200 := by decide
            have h1 : 17200 ≤ 400 * sk := by
              calc 17200 = 400 * 43 := by decide
                _ ≤ 400 * sk := Nat.mul_le_mul_left 400 hsk_ge
            omega
        refine ⟨F, hfree, hsat, ?_⟩
        change F.length ≤ 11 * k + 200 * sk + 10
        change 2 * F.length ≤ 31 * k + 20 at h2F
        omega
      · have hk_big : 1912 ≤ k := by omega
        have hsk_ge : 43 ≤ sk := by
          by_cases h : 43 ≤ sk; exact h
          have hle43 : sk + 1 ≤ 43 := by omega
          have h1 : k < (sk + 1) * (sk + 1) := Nat.lt_succ_sqrt k
          have h2 : (sk + 1) * (sk + 1) ≤ 43 * 43 := Nat.mul_le_mul hle43 hle43
          omega
        have hsqrt_mono : ∀ {a b : Nat}, a ≤ b → Nat.sqrt a ≤ Nat.sqrt b := fun {a b} hab => by
          by_cases h : Nat.sqrt a ≤ Nat.sqrt b; exact h
          have h1 : Nat.sqrt b + 1 ≤ Nat.sqrt a := by omega
          have h2 : (Nat.sqrt b + 1) * (Nat.sqrt b + 1) ≤ Nat.sqrt a * Nat.sqrt a := Nat.mul_le_mul h1 h1
          have h3 : Nat.sqrt a * Nat.sqrt a ≤ a := Nat.sqrt_le a
          have h4 : b < (Nat.sqrt b + 1) * (Nat.sqrt b + 1) := Nat.lt_succ_sqrt b
          omega
        have htail_rec : ∀ d, d ≤ k →
            ∃ H : List (Fin d → Bool),
              (∃ A ∈ H, SetEq A (emptySet d)) ∧
              (∃ A ∈ H, SetEq A (fullSet d)) ∧
              isNPlusSaturated H ∧
              3 * H.length + 7 ≤ 200 * sk + 10 := by
          intro d hdk
          by_cases hd11 : d ≤ 11
          · rcases sat_exists_le_pow2 d with ⟨H, hE0, hE1, hHsat, hHlen⟩
            have hpow : 2 ^ d ≤ 2 ^ 11 := by
              have : ∀ a b, a ≤ b → 2 ^ a ≤ 2 ^ b := fun a b h => by
                induction h with
                | refl => exact Nat.le_refl _
                | step _ ihp => exact Nat.le_trans ihp (by simp [Nat.pow_succ]; omega)
              exact this d 11 hd11
            have : 2 ^ 11 = 2048 := by decide
            exact ⟨H, hE0, hE1, hHsat, by omega⟩
          · have hd12 : 12 ≤ d := by omega
            have hd_lt : d < n := by
              have : k ≤ m := by
                calc k = 1 * k := (Nat.one_mul k).symm
                  _ ≤ k * k := Nat.mul_le_mul_right k (by omega)
                  _ ≤ m := hk_sq
              omega
            rcases ih d hd_lt hd12 with ⟨H, _, hHsat, hHlen⟩
            have hE0 : ∃ A ∈ H, SetEq A (emptySet d) := by
              apply Classical.byContradiction; intro hno
              rcases hHsat.2 (emptySet d) (fun ⟨A, hA, heq⟩ => hno ⟨A, hA, setEq_symm heq⟩) with
                ⟨a, b, c, X, Y, ha, hb, hc, hX, hY, hnp⟩
              have hne := empty_not_nplus_any hnp
              have toH : ∀ {u}, u ∈ (emptySet d :: H) → ¬ SetEq u (emptySet d) → u ∈ H := fun hu hnu => by
                cases List.mem_cons.mp hu with
                | inl h => exact absurd (by subst h; exact setEq_refl _) hnu
                | inr h => exact h
              exact hHsat.1 a b c X Y (toH ha hne.1) (toH hb hne.2.1) (toH hc hne.2.2.1) (toH hX hne.2.2.2.1) (toH hY hne.2.2.2.2) hnp
            have hE1 : ∃ A ∈ H, SetEq A (fullSet d) := by
              apply Classical.byContradiction; intro hno
              rcases hHsat.2 (fullSet d) (fun ⟨A, hA, heq⟩ => hno ⟨A, hA, setEq_symm heq⟩) with
                ⟨a, b, c, X, Y, ha, hb, hc, hX, hY, hnp⟩
              have hne := full_not_nplus_any hnp
              have toH : ∀ {u}, u ∈ (fullSet d :: H) → ¬ SetEq u (fullSet d) → u ∈ H := fun hu hnu => by
                cases List.mem_cons.mp hu with
                | inl h => exact absurd (by subst h; exact setEq_refl _) hnu
                | inr h => exact h
              exact hHsat.1 a b c X Y (toH ha hne.1) (toH hb hne.2.1) (toH hc hne.2.2.1) (toH hX hne.2.2.2.1) (toH hY hne.2.2.2.2) hnp
            have hs1 : Nat.sqrt (d - 3) ≤ sk := hsqrt_mono (by omega)
            have hs2 : Nat.sqrt (Nat.sqrt (d - 3)) ≤ ssk := hsqrt_mono hs1
            have hstep : 600 * ssk + 27 ≤ 167 * sk := by
              by_cases hssk6 : ssk ≤ 6
              · omega
              · have hssk7 : 7 ≤ ssk := by omega
                have hsk_sq : ssk * ssk ≤ sk := Nat.sqrt_le sk
                have h7 : 7 * ssk ≤ sk := by
                  calc 7 * ssk ≤ ssk * ssk := Nat.mul_le_mul_right ssk hssk7
                    _ ≤ sk := hsk_sq
                omega
            exact ⟨H, hE0, hE1, hHsat, by omega⟩
        by_cases hmid : m < k * (k + 1)
        · let r := m - k * k
          have hr_lt : r < k := by have : k * (k + 1) = k * k + k := Nat.mul_succ k k; omega
          by_cases hr0 : r = 0
          · rcases nplus_sat_upper n hn with ⟨F, hfree, hsat, _, _, hsq, _⟩
            refine ⟨F, hfree, hsat, ?_⟩
            have h1 : F.length ≤ 6 * k + 8 := hsq (by change m = k * k; omega)
            change F.length ≤ 11 * k + 200 * sk + 10; omega
          · rcases htail_rec r (Nat.le_of_lt hr_lt) with ⟨H, hE0, hE1, hHsat, hHbd⟩
            let T := sqPart k 0 hk3 (by omega)
            rcases extFamily_spec T r (by omega) H hE0 hE1 hHsat with ⟨hsat_e, hlen_e⟩
            have hTlen : T.family.length ≤ 6 * k + 8 := (sqPart_length_le k 0 hk3 (by omega)).2.2 rfl
            have heq : (k * k + 0 + 3) + r = n := by omega
            rcases transport_spec heq (extFamily T r H) hsat_e with ⟨hsat', hlen'⟩
            refine ⟨transportFamily heq (extFamily T r H), hsat'.1, hsat', ?_⟩
            change (transportFamily heq (extFamily T r H)).length ≤ 11 * k + 200 * sk + 10
            rw [hlen']; omega
        · let s := m - k * (k + 1)
          have hs_le : s ≤ k := by have : (k + 1) * (k + 1) = k * (k + 1) + (k + 1) := Nat.succ_mul k (k + 1); omega
          by_cases hs0 : s = 0
          · rcases nplus_sat_upper n hn with ⟨F, hfree, hsat, _, _, _, hrect⟩
            refine ⟨F, hfree, hsat, ?_⟩
            have h1 : F.length ≤ 8 * k + 10 := hrect (by change m = k * (k + 1); omega)
            change F.length ≤ 11 * k + 200 * sk + 10; omega
          · rcases htail_rec s hs_le with ⟨H, hE0, hE1, hHsat, hHbd⟩
            let T := rectPart k 0 hk3 (Nat.zero_le k)
            rcases extFamily_spec T s (by omega) H hE0 hE1 hHsat with ⟨hsat_e, hlen_e⟩
            have hTlen : T.family.length ≤ 8 * k + 10 := (rectPart_length_le k 0 hk3 (Nat.zero_le k)).2.2 rfl
            have heq : (k * (k + 1) + 0 + 3) + s = n := by omega
            rcases transport_spec heq (extFamily T s H) hsat_e with ⟨hsat', hlen'⟩
            refine ⟨transportFamily heq (extFamily T s H), hsat'.1, hsat', ?_⟩
            change (transportFamily heq (extFamily T s H)).length ≤ 11 * k + 200 * sk + 10
            rw [hlen']; omega
  exact hmain n hn

theorem nplus_sat_limsup_11 (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    ∃ N : Nat, ∀ n ≥ N, ∃ F : List (Fin n → Bool),
      isNPlusFree F ∧ isNPlusSaturated F ∧
      q * F.length ≤ (11 * q + p) * Nat.sqrt (n - 3) := by
  let sk0 := 200 * q + 10
  let k0 := sk0 * sk0
  refine ⟨k0 * k0 + 3, fun n hn => ?_⟩
  have h12 : 12 ≤ n := by
    have hsk0 : 210 ≤ sk0 := by omega
    have hk0 : 210 * 210 ≤ k0 := Nat.mul_le_mul hsk0 hsk0
    have : 210 * 210 ≤ k0 * k0 := by
      calc 210 * 210 = 1 * (210 * 210) := (Nat.one_mul _).symm
        _ ≤ k0 * k0 := Nat.mul_le_mul (by omega) hk0
    omega
  rcases nplus_sat_11sqrt n h12 with ⟨F, hfree, hsat, hlen⟩
  refine ⟨F, hfree, hsat, ?_⟩
  let k := Nat.sqrt (n - 3)
  let sk := Nat.sqrt k
  have hle_sq_sqrt : ∀ {a b : Nat}, a * a ≤ b → a ≤ Nat.sqrt b := fun {a b} hab => by
    by_cases h : a ≤ Nat.sqrt b; exact h
    have h1 : Nat.sqrt b + 1 ≤ a := by omega
    have h2 : (Nat.sqrt b + 1) * (Nat.sqrt b + 1) ≤ a * a := Nat.mul_le_mul h1 h1
    have h3 : b < (Nat.sqrt b + 1) * (Nat.sqrt b + 1) := Nat.lt_succ_sqrt b
    omega
  have hk_ge : k0 ≤ k := hle_sq_sqrt (by omega)
  have hsk_ge : sk0 ≤ sk := hle_sq_sqrt hk_ge
  have hsk_sq : sk * sk ≤ k := Nat.sqrt_le k
  have h1 : q * (200 * sk + 10) ≤ sk * sk := by
    have : 200 * q * sk + 10 * q ≤ sk0 * sk := by
      have : 10 * q ≤ 10 * sk := Nat.mul_le_mul_left 10 (by omega)
      simp only [sk0, Nat.add_mul]; omega
    have h2 : sk0 * sk ≤ sk * sk := Nat.mul_le_mul_right sk hsk_ge
    have h3 : q * (200 * sk + 10) = 200 * q * sk + 10 * q := by
      rw [Nat.mul_add, ← Nat.mul_assoc q 200 sk, Nat.mul_comm q 200, Nat.mul_comm q 10]
    omega
  have h2 : q * (200 * sk + 10) ≤ p * k := by
    calc q * (200 * sk + 10) ≤ sk * sk := h1
      _ ≤ k := hsk_sq
      _ = 1 * k := (Nat.one_mul k).symm
      _ ≤ p * k := Nat.mul_le_mul_right k hp
  calc q * F.length ≤ q * (11 * k + 200 * sk + 10) := Nat.mul_le_mul_left q hlen
    _ = 11 * q * k + q * (200 * sk + 10) := by
        rw [show 11 * k + 200 * sk + 10 = 11 * k + (200 * sk + 10) by omega, Nat.mul_add]
        congr 1; rw [← Nat.mul_assoc q 11 k, Nat.mul_comm q 11]
    _ ≤ 11 * q * k + p * k := Nat.add_le_add_left h2 _
    _ = (11 * q + p) * k := (Nat.add_mul (11 * q) p k).symm

end NPlusSat

#print axioms NPlusSat.nplus_sat_11sqrt
#print axioms NPlusSat.nplus_sat_limsup_11
#print axioms NPlusSat.nplus_sat_upper
#print axioms NPlusSat.isNPlus_gives_embedding
