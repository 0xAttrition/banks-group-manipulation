module

public import Mathlib

@[expose] public section

/-!
# A group of voters can manipulate the Banks set: proof

Strict preferences, strict majority tournaments. Every member of the group strictly prefers every
alternative that wins after the lie to every alternative that wins under honest voting.
-/

namespace BanksGroup

/-! ## Definitions used in the statement -/

/-- A strict tournament on `Fin n`. -/
structure Tournament (n : Nat) where
  beats : Fin n → Fin n → Bool
  irrefl : ∀ v : Fin n, beats v v = false
  complete_asym : ∀ u v : Fin n, u ≠ v → beats u v = !beats v u

/-- `beats` is transitive on `S`. -/
def IsTransitiveSubset {n : Nat} (T : Tournament n) (S : Fin n → Bool) : Prop :=
  ∀ a b c : Fin n, S a = true → S b = true → S c = true →
    T.beats a b = true → T.beats b c = true → T.beats a c = true

/-- `v` is in `S` and beats everything else in `S`. -/
def IsTopOf {n : Nat} (T : Tournament n) (S : Fin n → Bool) (v : Fin n) : Prop :=
  S v = true ∧ ∀ u : Fin n, S u = true → u ≠ v → T.beats v u = true

/-- `S` is an inclusion-maximal transitive subtournament of `T`. -/
def IsMaximalTransitive {n : Nat} (T : Tournament n) (S : Fin n → Bool) : Prop :=
  IsTransitiveSubset T S ∧
  ∀ S' : Fin n → Bool, IsTransitiveSubset T S' →
    (∀ x : Fin n, S x = true → S' x = true) →
    (∀ x : Fin n, S' x = true → S x = true)

/-- The Banks set: tops of the inclusion-maximal transitive subtournaments. -/
def InBanks {n : Nat} (T : Tournament n) (v : Fin n) : Prop :=
  ∃ S : Fin n → Bool, IsMaximalTransitive T S ∧ IsTopOf T S v

/-- A strict ranking of `Fin n`; a smaller `pos` is better. -/
structure Ranking (n : Nat) where
  pos : Fin n → Fin n
  inj : ∀ u v : Fin n, pos u = pos v → u = v

/-- Strict Kelly dominance of `Y` over `X` for a voter with ranking `P`. -/
def KellyDominates {n : Nat} (P : Ranking n) (Y X : Fin n → Prop) : Prop :=
  (∀ y x : Fin n, Y y → X x → y = x ∨ P.pos y < P.pos x) ∧
  (∃ y x : Fin n, Y y ∧ X x ∧ P.pos y < P.pos x)

/-- Number of voters in `R` who prefer `a` to `b`. -/
def voteCount {n : Nat} (R : List (Ranking n)) (a b : Fin n) : Nat :=
  (R.filter fun P => decide (P.pos a < P.pos b)).length

/-- `T` is the majority relation of `R`. -/
def MajorityTournamentOf {n : Nat} (R : List (Ranking n)) (T : Tournament n) : Prop :=
  ∀ a b : Fin n, T.beats a b = decide (voteCount R b a < voteCount R a b)

/-! ## Tournaments on arbitrary types -/

def Tour {α : Type} (r : α → α → Prop) : Prop :=
  (∀ a, ¬ r a a) ∧ ∀ a b, a ≠ b → (r a b ↔ ¬ r b a)

def Tr {α : Type} (r : α → α → Prop) (S : Finset α) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, r a b → r b c → r a c

theorem Tr.mono {α : Type} {r : α → α → Prop} {S S' : Finset α} (h : Tr r S) (hs : S' ⊆ S) :
    Tr r S' :=
  fun a ha b hb c hc => h a (hs ha) b (hs hb) c (hs hc)

theorem Tour.asymm {α : Type} {r : α → α → Prop} (h : Tour r) {a b : α} (hab : r a b) :
    ¬ r b a := by
  have hne : a ≠ b := by rintro rfl; exact h.1 _ hab
  exact (h.2 a b hne).1 hab

theorem Tour.total {α : Type} {r : α → α → Prop} (h : Tour r) {a b : α} (hne : a ≠ b) :
    r a b ∨ r b a := by
  by_cases hb : r b a
  · exact Or.inr hb
  · exact Or.inl ((h.2 a b hne).2 hb)

theorem exists_top {α : Type} [DecidableEq α] {r : α → α → Prop} (h : Tour r) (S : Finset α) :
    Tr r S → S.Nonempty → ∃ p ∈ S, ∀ q ∈ S, q ≠ p → r p q := by
  induction S using Finset.induction_on with
  | empty => intro _ h0; exact absurd h0 (by simp)
  | insert a S ha ih =>
    intro ht _
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨a, by simp, by simp⟩
    · obtain ⟨p, hp, hpt⟩ := ih (ht.mono (Finset.subset_insert a S)) hS
      have hap : a ≠ p := by rintro rfl; exact ha hp
      rcases h.total hap with h1 | h1
      · refine ⟨a, Finset.mem_insert_self _ _, fun q hq hqa => ?_⟩
        have hqS : q ∈ S := (Finset.mem_insert.1 hq).resolve_left hqa
        by_cases hqp : q = p
        · rw [hqp]; exact h1
        · exact ht a (Finset.mem_insert_self _ _) p (Finset.mem_insert_of_mem hp) q hq h1
            (hpt q hqS hqp)
      · refine ⟨p, Finset.mem_insert_of_mem hp, fun q hq hqp => ?_⟩
        rcases Finset.mem_insert.1 hq with rfl | hqS
        · exact h1
        · exact hpt q hqS hqp

theorem enum {α : Type} [DecidableEq α] {r : α → α → Prop} (h : Tour r) (t : ℕ) :
    ∀ S : Finset α, Tr r S → t ≤ S.card →
      ∃ u : Fin t → α, (∀ i, u i ∈ S) ∧ ∀ i j, i < j → r (u i) (u j) := by
  induction t with
  | zero => intro S _ _; exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ t ih =>
    intro S hS hc
    obtain ⟨p, hp, hpt⟩ := exists_top h S hS (Finset.card_pos.1 (by omega))
    obtain ⟨u, hu, hur⟩ := ih (S.erase p) (hS.mono (Finset.erase_subset _ _))
      (by rw [Finset.card_erase_of_mem hp]; omega)
    refine ⟨Fin.cons p u, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hp
      · simpa using Finset.mem_of_mem_erase (hu i)
    · intro i j
      refine Fin.cases ?_ (fun j => ?_) j
      · intro hij; exact absurd hij (Fin.not_lt_zero i)
      · refine Fin.cases ?_ (fun i => ?_) i
        · intro _
          simpa using hpt _ (Finset.mem_of_mem_erase (hu j)) (Finset.ne_of_mem_erase (hu j))
        · intro hij
          simpa using hur i j (Fin.succ_lt_succ_iff.1 hij)

/-! ## Erdős–Moser: tournaments with short chains -/

theorem count_prescribed {β P : Type} [Fintype β] [DecidableEq β] [Fintype P] [DecidableEq P]
    (co : P → β) (hco : Function.Injective co) (val : P → Bool) (B : Finset (β → Bool))
    (hB : ∀ f ∈ B, ∀ p, f (co p) = val p) :
    B.card * 2 ^ Fintype.card P ≤ 2 ^ Fintype.card β := by
  have h1 : (B ×ˢ (Finset.univ : Finset (P → Bool))).card ≤
      (Finset.univ : Finset (β → Bool)).card := by
    apply Finset.card_le_card_of_injOn (fun x => Function.extend co x.2 x.1)
    · intro x _; simp
    · rintro ⟨f, g⟩ hf ⟨f', g'⟩ hf' heq
      have hf1 : f ∈ B := by simpa using hf
      have hf1' : f' ∈ B := by simpa using hf'
      have hg : g = g' := by
        funext p
        have := congrFun heq (co p)
        simpa [hco.extend_apply] using this
      have hff : f = f' := by
        funext x
        by_cases hx : ∃ p, co p = x
        · obtain ⟨p, rfl⟩ := hx
          rw [hB f hf1, hB f' hf1']
        · have := congrFun heq x
          simpa [Function.extend_apply' _ _ _ hx] using this
      rw [hg, hff]
  simpa [Finset.card_product] using h1

theorem erdos_moser (α : Type) [Fintype α] [DecidableEq α] (L : ℕ) (hL : Fintype.card α ≤ 2 ^ L) :
    ∃ r : α → α → Prop, Tour r ∧ ∀ S, Tr r S → S.card ≤ 2 * L + 1 := by
  classical
  let key : α → ℕ := fun a => (Fintype.equivFin α a).val
  have hkey : ∀ a b, key a = key b → a = b := fun a b h =>
    (Fintype.equivFin α).injective (Fin.ext h)
  let rel : (α × α → Bool) → α → α → Prop := fun f a b =>
    (key a < key b ∧ f (a, b) = true) ∨ (key b < key a ∧ f (b, a) = false)
  have hrel : ∀ f, Tour (rel f) := by
    intro f
    refine ⟨fun a h => ?_, fun a b hne => ?_⟩
    · rcases h with h | h <;> exact absurd h.1 (lt_irrefl _)
    · have hk : key a ≠ key b := fun h => hne (hkey _ _ h)
      rcases lt_or_gt_of_ne hk with h | h
      · have h' := h.not_gt
        simp [rel, h, h']
      · have h' := h.not_gt
        simp [rel, h, h']
  by_contra hcon
  push Not at hcon
  let t := 2 * L + 2
  let P := Σ j : Fin t, Fin j.val
  have hP : Fintype.card P = (L + 1) * (2 * L + 1) := by
    have h1 : Fintype.card P = ∑ i ∈ Finset.range t, i := by
      simp only [P, Fintype.card_sigma, Fintype.card_fin]
      exact Fin.sum_univ_eq_sum_range (fun i => i) t
    have h2 := Finset.sum_range_id_mul_two t
    rw [← h1] at h2
    have h3 : t * (t - 1) = ((L + 1) * (2 * L + 1)) * 2 := by
      have : t - 1 = 2 * L + 1 := by omega
      rw [this]; simp only [t]; ring
    omega
  let B : (Fin t → α) → Finset (α × α → Bool) := fun u =>
    Finset.univ.filter fun f => ∀ i j, i < j → rel f (u i) (u j)
  have hBcard : ∀ u, (B u).card * 2 ^ Fintype.card P ≤ 2 ^ Fintype.card (α × α) := by
    intro u
    rcases (B u).eq_empty_or_nonempty with h0 | ⟨f0, hf0⟩
    · rw [h0]; simp
    have hf0' : ∀ i j, i < j → rel f0 (u i) (u j) := by simpa [B] using hf0
    have hui : ∀ i j, u i = u j → i = j := by
      intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have := hf0' _ _ h; rw [hij] at this; exact (hrel f0).1 _ this
      · have := hf0' _ _ h; rw [hij] at this; exact (hrel f0).1 _ this
    let lo : P → Fin t := fun p => ⟨p.2.val, p.2.isLt.trans p.1.isLt⟩
    have hlo : ∀ p : P, lo p < p.1 := fun p => p.2.isLt
    have hPext : ∀ p q : P, lo p = lo q → p.1 = q.1 → p = q := by
      rintro ⟨j, i⟩ ⟨j', i'⟩ h1 h2
      dsimp at h2
      subst h2
      have : i = i' := Fin.ext (by simpa [lo] using h1)
      rw [this]
    refine count_prescribed
      (fun p : P => if key (u (lo p)) < key (u p.1) then (u (lo p), u p.1) else (u p.1, u (lo p)))
      ?_ (fun p => decide (key (u (lo p)) < key (u p.1))) (B u) ?_
    · intro p q hpq
      have hp := hlo p
      have hq := hlo q
      dsimp only at hpq
      split_ifs at hpq <;> rw [Prod.mk.injEq] at hpq <;>
        have e1 := hui _ _ hpq.1 <;> have e2 := hui _ _ hpq.2
      · exact hPext _ _ e1 e2
      · rw [e1, e2] at hp; exact absurd hp hq.not_gt
      · rw [e1, e2] at hp; exact absurd hp hq.not_gt
      · exact hPext _ _ e2 e1
    · intro f hf p
      have hf' : ∀ i j, i < j → rel f (u i) (u j) := by simpa [B] using hf
      rcases hf' _ _ (hlo p) with h | h
      · simp [h.1, h.2]
      · simp [h.1.not_gt, h.2]
  have hcover : (Finset.univ : Finset (α × α → Bool)) ⊆ Finset.univ.biUnion B := by
    intro f _
    obtain ⟨S, hS, hSc⟩ := hcon (rel f) (hrel f)
    obtain ⟨u, _, hu⟩ := enum (hrel f) t S hS (by omega)
    exact Finset.mem_biUnion.2 ⟨u, Finset.mem_univ _, by simpa [B] using hu⟩
  have h1 : 2 ^ Fintype.card (α × α) ≤ ∑ u, (B u).card := by
    have := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    simpa using this
  have h2 : 2 ^ Fintype.card (α × α) * 2 ^ Fintype.card P ≤
      (Fintype.card α) ^ t * 2 ^ Fintype.card (α × α) := by
    calc _ ≤ (∑ u, (B u).card) * 2 ^ Fintype.card P := Nat.mul_le_mul_right _ h1
      _ = ∑ u, (B u).card * 2 ^ Fintype.card P := Finset.sum_mul _ _ _
      _ ≤ ∑ _u : Fin t → α, 2 ^ Fintype.card (α × α) := Finset.sum_le_sum fun u _ => hBcard u
      _ = _ := by simp
  have h3 : 2 ^ Fintype.card P ≤ (Fintype.card α) ^ t := by
    rw [mul_comm] at h2
    exact Nat.le_of_mul_le_mul_right h2 (by positivity)
  have h4 : 2 ^ Fintype.card P ≤ 2 ^ (L * t) := by
    rw [pow_mul]; exact h3.trans (Nat.pow_le_pow_left hL t)
  have h5 := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 h4
  rw [hP] at h5
  simp only [t] at h5
  nlinarith

/-! ## The gadget -/

theorem exists_tuple {O : Type} (S : Finset O) (A : ℕ) (h : S.card ≤ A) :
    ∃ w : Fin A → Option O, ∀ o ∈ S, ∃ m, w m = some o := by
  refine ⟨fun m => if hm : m.val < S.card then some (S.equivFin.symm ⟨m.val, hm⟩).val else none,
    fun o ho => ?_⟩
  refine ⟨⟨(S.equivFin ⟨o, ho⟩).val, (S.equivFin ⟨o, ho⟩).isLt.trans_le h⟩, ?_⟩
  simp

/-- Levels `0, …, r-1`; a chain that avoids level `i` is dominated by almost `2^k` members of
level `i`. All sizes are polynomial in `k`. -/
theorem gadget_aux (r : ℕ) : ∃ e : ℕ, ∀ k : ℕ, 2 ≤ k →
    ∃ (O : Type) (_ : Fintype O) (_ : DecidableEq O) (R : O → O → Prop) (lev : O → ℕ),
      Tour R ∧ (∀ o, lev o < r) ∧ Fintype.card O ≤ 2 ^ (k ^ e) ∧
      (∀ S, Tr R S → S.card ≤ k ^ e) ∧
      ∀ i < r, ∀ S, Tr R S → (∀ s ∈ S, lev s ≠ i) →
        ∃ Z : Finset O, (∀ o ∈ Z, lev o = i ∧ ∀ s ∈ S, R o s) ∧
          2 ^ k ≤ Z.card + S.card * k ^ e := by
  classical
  induction r with
  | zero =>
    refine ⟨0, fun k _ => ⟨Empty, inferInstance, inferInstance, fun _ _ => False, fun _ => 0,
      ⟨fun a => a.elim, fun a => a.elim⟩, fun a => a.elim, by simp, fun S _ => ?_,
      fun i hi => absurd hi (Nat.not_lt_zero i)⟩⟩
    rw [Finset.eq_empty_of_isEmpty S]; simp
  | succ r ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨2 * e + 4, fun k hk => ?_⟩
    obtain ⟨O, _, _, R, lev, hT, hlev, hcard, hch, hdom⟩ := he k hk
    set A := k ^ e with hA
    have hA1 : 1 ≤ A := Nat.one_le_pow _ _ (by omega)
    let V := Fin (2 ^ k) × (Fin A → Option O)
    let L := k + (A + 1) * A
    have hV : Fintype.card V ≤ 2 ^ L := by
      have h1 : Fintype.card V = 2 ^ k * (Fintype.card O + 1) ^ A := by
        simp [V, Fintype.card_prod]
      have h2 : Fintype.card O + 1 ≤ 2 ^ (A + 1) := by
        have : 1 ≤ 2 ^ A := Nat.one_le_two_pow
        rw [pow_succ]; omega
      rw [h1]
      simp only [L]
      rw [pow_add, pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 A)
    obtain ⟨Q, hQ, hQch⟩ := erdos_moser V L hV
    have hbig : A + 2 * L + 1 ≤ k ^ (2 * e + 4) := by
      have h1 : k ^ (2 * e + 4) = k ^ 4 * A ^ 2 := by rw [hA]; ring
      have h2 : 8 * k ≤ k ^ 4 := by
        have : 2 ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left hk 3
        calc 8 * k ≤ k ^ 3 * k := Nat.mul_le_mul_right k (by simpa using this)
          _ = k ^ 4 := by ring
      have h3 : A ≤ A ^ 2 := by nlinarith
      have h4 : 1 ≤ A ^ 2 := by nlinarith
      have h5 : 8 * k * A ^ 2 ≤ k ^ 4 * A ^ 2 := Nat.mul_le_mul_right _ h2
      have h6 : 2 * k + 6 * A ^ 2 ≤ 8 * k * A ^ 2 := by nlinarith
      rw [h1]
      refine le_trans ?_ (h6.trans h5)
      simp only [L]
      nlinarith
    have hAle : A ≤ k ^ (2 * e + 4) := by omega
    let W : V → O → Prop := fun v o => ∃ m, v.2 m = some o
    let R' : O ⊕ V → O ⊕ V → Prop := fun a b =>
      match a, b with
      | .inl a, .inl b => R a b
      | .inr a, .inr b => Q a b
      | .inr v, .inl o => W v o
      | .inl o, .inr v => ¬ W v o
    have hsplit : ∀ S, Tr R' S → Tr R S.toLeft ∧ Tr Q S.toRight := by
      intro S hS
      constructor
      · intro a ha b hb c hc
        exact hS (.inl a) (by simpa using ha) (.inl b) (by simpa using hb) (.inl c)
          (by simpa using hc)
      · intro a ha b hb c hc
        exact hS (.inr a) (by simpa using ha) (.inr b) (by simpa using hb) (.inr c)
          (by simpa using hc)
    refine ⟨O ⊕ V, inferInstance, inferInstance, R', Sum.elim lev (fun _ => r), ?_, ?_, ?_, ?_, ?_⟩
    · constructor
      · rintro (a | a)
        · exact hT.1 a
        · exact hQ.1 a
      · rintro (a | a) (b | b) hne
        · exact hT.2 a b (fun h => hne (by rw [h]))
        · exact Iff.rfl
        · exact not_not.symm
        · exact hQ.2 a b (fun h => hne (by rw [h]))
    · rintro (a | a)
      · exact (hlev a).trans (Nat.lt_succ_self r)
      · exact Nat.lt_succ_self r
    · have h1 : Fintype.card (O ⊕ V) ≤ 2 ^ A + 2 ^ L := by
        rw [Fintype.card_sum]; exact Nat.add_le_add hcard hV
      have h2 : 2 ^ A ≤ 2 ^ (A + L) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 2 ^ L ≤ 2 ^ (A + L) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h4 : 2 ^ (A + L + 1) ≤ 2 ^ (k ^ (2 * e + 4)) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ] at h4
      omega
    · intro S hS
      have h1 := hch _ (hsplit S hS).1
      have h2 := hQch _ (hsplit S hS).2
      have h3 := Finset.card_toLeft_add_card_toRight (u := S)
      omega
    · intro i hi S hS hav
      have h3 := Finset.card_toLeft_add_card_toRight (u := S)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · obtain ⟨Z, hZ, hZc⟩ := hdom i hi S.toLeft (hsplit S hS).1
          (fun s hs => hav (.inl s) (by simpa using hs))
        let U : Finset O := S.toRight.biUnion fun v => Finset.univ.filter (W v)
        have hU : U.card ≤ S.toRight.card * A := by
          refine Finset.card_biUnion_le_card_mul _ _ _ fun v _ => ?_
          have hsub : (Finset.univ.filter (W v)).map ⟨some, Option.some_injective O⟩ ⊆
              Finset.univ.image v.2 := by
            intro x hx
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            obtain ⟨o, ⟨m, hm⟩, rfl⟩ := hx
            exact Finset.mem_image.2 ⟨m, Finset.mem_univ _, hm⟩
          have := (Finset.card_le_card hsub).trans Finset.card_image_le
          simpa using this
        refine ⟨(Z \ U).map ⟨Sum.inl, Sum.inl_injective⟩, ?_, ?_⟩
        · intro x hx
          simp only [Finset.mem_map, Finset.mem_sdiff] at hx
          obtain ⟨o, ⟨hoZ, hoU⟩, rfl⟩ := hx
          refine ⟨(hZ o hoZ).1, ?_⟩
          rintro (s | v) hs
          · exact (hZ o hoZ).2 s (by simpa using hs)
          · intro hW
            exact hoU (Finset.mem_biUnion.2 ⟨v, by simpa using hs, by simpa using hW⟩)
        · rw [Finset.card_map]
          have h4 : Z.card ≤ (Z \ U).card + U.card := by
            have := Finset.le_card_sdiff U Z
            omega
          have h5 : S.card * A ≤ S.card * k ^ (2 * e + 4) := Nat.mul_le_mul_left _ hAle
          have h6 : S.card * A = S.toLeft.card * A + S.toRight.card * A := by
            rw [← h3, Nat.add_mul]
          omega
      · obtain ⟨w, hw⟩ := exists_tuple S.toLeft A (hch _ (hsplit S hS).1)
        refine ⟨Finset.univ.map ⟨fun c : Fin (2 ^ k) => (Sum.inr (c, w) : O ⊕ V), ?_⟩, ?_, ?_⟩
        · intro c c' h
          exact congrArg Prod.fst (Sum.inr.inj h)
        · intro x hx
          simp only [Finset.mem_map, Finset.mem_univ, true_and] at hx
          obtain ⟨c, rfl⟩ := hx
          refine ⟨rfl, ?_⟩
          rintro (s | v) hs
          · exact hw s (by simpa using hs)
          · exact absurd rfl (hav _ hs)
        · simp

theorem exists_k (e : ℕ) : ∃ k : ℕ, 2 ≤ k ∧ k ^ e * k ^ e < 2 ^ k := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt (e + e) (r := (2 : ℝ)) (by norm_num)
  have h1 := (h.eventually (gt_mem_nhds (zero_lt_one))).and (Filter.eventually_ge_atTop 2)
  obtain ⟨k, hk, hk2⟩ := h1.exists
  refine ⟨k, hk2, ?_⟩
  rw [div_lt_one (by positivity)] at hk
  rw [← pow_add]
  exact_mod_cast hk

/-- Every chain that avoids level `i` is dominated by a member of level `i`. -/
theorem gadget (ι : Type) [Fintype ι] :
    ∃ (O : Type) (_ : Fintype O) (_ : DecidableEq O) (R : O → O → Prop) (lev : O → ι),
      Tour R ∧ ∀ i, ∀ S, Tr R S → (∀ s ∈ S, lev s ≠ i) → ∃ o, lev o = i ∧ ∀ s ∈ S, R o s := by
  obtain ⟨e, he⟩ := gadget_aux (Fintype.card ι)
  obtain ⟨k, hk, hk2⟩ := exists_k e
  obtain ⟨O, i1, i2, R, lev, hT, hlev, -, hch, hdom⟩ := he k hk
  let E := Fintype.equivFin ι
  refine ⟨O, i1, i2, R, fun o => E.symm ⟨lev o, hlev o⟩, hT, fun i S hS hav => ?_⟩
  have hiff : ∀ o, E.symm ⟨lev o, hlev o⟩ = i ↔ lev o = (E i).val := by
    intro o
    rw [Equiv.symm_apply_eq, Fin.ext_iff]
  obtain ⟨Z, hZ, hZc⟩ := hdom (E i).val (E i).isLt S hS (fun s hs h => hav s hs ((hiff s).2 h))
  have h1 : S.card * k ^ e ≤ k ^ e * k ^ e := Nat.mul_le_mul_right _ (hch S hS)
  obtain ⟨o, ho⟩ := Finset.card_pos.1 (show 0 < Z.card by omega)
  exact ⟨o, (hiff o).2 (hZ o ho).1, (hZ o ho).2⟩

/-! ## One side: the Banks set avoids a blow-up of `D` -/

/-- `O` keeps its own arcs, `Y` is a blow-up of `D` along `p`, and `o` beats `y` iff
`p y` is covered by the level of `o`. -/
def glue {O Y D ι : Type} (R : O → O → Prop) (lev : O → ι) (cov : ι → D → Prop)
    (E : D → D → Prop) (Q : Y → Y → Prop) (p : Y → D) : O ⊕ Y → O ⊕ Y → Prop
  | .inl a, .inl b => R a b
  | .inr a, .inr b => E (p a) (p b) ∨ (p a = p b ∧ Q a b)
  | .inl o, .inr y => cov (lev o) (p y)
  | .inr y, .inl o => ¬ cov (lev o) (p y)

theorem glue_tour {O Y D ι : Type} {R : O → O → Prop} (lev : O → ι) (cov : ι → D → Prop)
    {E : D → D → Prop} {Q : Y → Y → Prop} (p : Y → D) (hR : Tour R) (hE : Tour E) (hQ : Tour Q) :
    Tour (glue R lev cov E Q p) := by
  constructor
  · rintro (a | a)
    · exact hR.1 a
    · rintro (h | h)
      · exact hE.1 _ h
      · exact hQ.1 _ h.2
  · rintro (a | a) (b | b) hne
    · exact hR.2 a b (fun h => hne (by rw [h]))
    · exact not_not.symm
    · exact Iff.rfl
    · have hab : a ≠ b := fun h => hne (by rw [h])
      change (E (p a) (p b) ∨ (p a = p b ∧ Q a b)) ↔ ¬ (E (p b) (p a) ∨ (p b = p a ∧ Q b a))
      by_cases hp : p a = p b
      · have := hE.1 (p b)
        have h2 := hQ.2 a b hab
        simp [hp, this, h2]
      · have h2 := hE.2 _ _ hp
        have hp' : ¬ p b = p a := fun h => hp h.symm
        simp [hp, hp', h2]

theorem glue_dom {O Y D ι : Type} [DecidableEq D] {R : O → O → Prop} (lev : O → ι)
    (cov : ι → D → Prop) {E : D → D → Prop} {Q : Y → Y → Prop} (p : Y → D) (hE : Tour E)
    (hcov : ∀ S, Tr E S → ∃ i, ∀ d ∈ S, cov i d)
    (hg : ∀ i, ∀ S, Tr R S → (∀ s ∈ S, lev s ≠ i) → ∃ o, lev o = i ∧ ∀ s ∈ S, R o s)
    (C : Finset (O ⊕ Y)) (hC : Tr (glue R lev cov E Q p) C) (y : Y) (hy : .inr y ∈ C)
    (htop : ∀ u ∈ C, u ≠ .inr y → glue R lev cov E Q p (.inr y) u) :
    ∃ z, ∀ u ∈ C, glue R lev cov E Q p z u := by
  have hD : Tr E (C.toRight.image p) := by
    intro a' ha' b' hb' c' hc' hab hbc
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ha'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hb'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hc'
    rcases hC (.inr a) (by simpa using ha) (.inr b) (by simpa using hb) (.inr c)
      (by simpa using hc) (Or.inl hab) (Or.inl hbc) with h | h
    · exact h
    · rw [h.1] at hab; exact absurd hbc (hE.asymm hab)
  obtain ⟨i, hi⟩ := hcov _ hD
  have hi' : ∀ y', .inr y' ∈ C → cov i (p y') := fun y' h =>
    hi _ (Finset.mem_image_of_mem p (by simpa using h))
  obtain ⟨o, ho, hoS⟩ := hg i C.toLeft
    (fun a ha b hb c hc => hC (.inl a) (by simpa using ha) (.inl b) (by simpa using hb) (.inl c)
      (by simpa using hc))
    (fun s hs h => by
      have h1 : ¬ cov (lev s) (p y) := htop (.inl s) (by simpa using hs) (by simp)
      rw [h] at h1
      exact h1 (hi' y hy))
  refine ⟨.inl o, ?_⟩
  rintro (s | y') hu
  · exact hoS s (by simpa using hu)
  · change cov (lev o) (p y')
    rw [ho]; exact hi' y' hu

/-! ## The two tournaments -/

theorem core : ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (_ : DecidableEq X)
    (_ : DecidableEq Y) (T T' : X ⊕ Y → X ⊕ Y → Prop), Nonempty X ∧ Tour T ∧ Tour T' ∧
    (∀ x y, T (.inl x) (.inr y) → T' (.inl x) (.inr y)) ∧
    (∀ C, Tr T C → ∀ y, .inr y ∈ C → (∀ u ∈ C, u ≠ .inr y → T (.inr y) u) →
      ∃ z, ∀ u ∈ C, T z u) ∧
    (∀ C, Tr T' C → ∀ x, .inl x ∈ C → (∀ u ∈ C, u ≠ .inl x → T' (.inl x) u) →
      ∃ z, ∀ u ∈ C, T' z u) := by
  classical
  -- `D1` has `2^15` vertices and chains of at most 31; `D2` is the set of partial 31-tuples of `D1`
  let D1 := Fin (2 ^ 15)
  let D2 := Fin 31 → Option D1
  obtain ⟨E1, hE1, hc1⟩ := erdos_moser D1 15 (by simp [D1])
  have hD2 : Fintype.card D2 ≤ 2 ^ (16 * 31) := by
    have h : Fintype.card D2 = (2 ^ 15 + 1) ^ 31 := by
      simp only [D2, D1, Fintype.card_fun, Fintype.card_option, Fintype.card_fin]
    rw [h, pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) 31
  obtain ⟨E2, hE2, hc2⟩ := erdos_moser D2 (16 * 31) hD2
  let J := Fin 993 → Option D2
  let cov1 : D2 → D1 → Prop := fun d a => ∃ m, d m = some a
  let cov2 : J → D2 → Prop := fun j d => ∃ m, j m = some d
  -- 993 * 31 < 2^15, so some vertex of `D1` is missed
  have hg : ∀ j : J, ∃ a : D1, ∀ d, cov2 j d → ¬ cov1 d a := by
    intro j
    by_contra hcon
    push Not at hcon
    choose d hd hda using hcon
    choose m hm using hd
    choose l hl using hda
    have hinj : Function.Injective (fun a => (m a, l a)) := by
      intro a b hab
      rw [Prod.mk.injEq] at hab
      have h1 : d a = d b := by
        have := hm a; rw [hab.1, hm b] at this; exact (Option.some.inj this).symm
      have := hl a
      rw [h1, hab.2, hl b] at this
      exact (Option.some.inj this).symm
    have := Fintype.card_le_of_injective _ hinj
    simp only [D1, Fintype.card_prod, Fintype.card_fin] at this
    norm_num at this
  choose g hg using hg
  obtain ⟨X, i1, i2, RX, levX, hRX, hdX⟩ := gadget D2
  obtain ⟨Y, i3, i4, RY, levY, hRY, hdY⟩ := gadget J
  let T := glue RX levX cov1 E1 RY (fun y => g (levY y))
  let T2 := glue RY levY cov2 E2 RX levX
  have hT2 : Tour T2 := glue_tour levY cov2 levX hRY hE2 hRX
  have hswap : ∀ C : Finset (X ⊕ Y), ∀ u, u ∈ C.map (Equiv.sumComm X Y).toEmbedding ↔
      u.swap ∈ C := by
    intro C u
    rw [Finset.mem_map_equiv]; rfl
  refine ⟨X, Y, i1, i3, i2, i4, T, fun a b => T2 a.swap b.swap, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨o, -⟩ := hdX (fun _ => none) ∅ (fun a ha => absurd ha (by simp)) (by simp)
    exact ⟨o⟩
  · exact glue_tour levX cov1 _ hRX hE1 hRY
  · exact ⟨fun a => hT2.1 _, fun a b hne => hT2.2 _ _ (fun h => hne (Sum.swap_leftInverse.injective h))⟩
  · intro x y h h2
    exact hg (levY y) (levX x) h2 h
  · intro C hC y hy htop
    exact glue_dom levX cov1 _ hE1 (fun S hS => exists_tuple S 31 (hc1 S hS)) hdX C hC y hy htop
  · intro C hC x hx htop
    obtain ⟨z, hz⟩ := glue_dom levY cov2 levX hE2
      (fun S hS => exists_tuple S 993 (hc2 S hS)) hdY (Q := RX)
      (C.map (Equiv.sumComm X Y).toEmbedding)
      (by
        intro a ha b hb c hc hab hbc
        have := hC a.swap ((hswap C a).1 ha) b.swap ((hswap C b).1 hb) c.swap ((hswap C c).1 hc)
        simp only [Sum.swap_swap] at this
        exact this hab hbc)
      x ((hswap C _).2 hx)
      (by
        intro u hu hne
        have := htop u.swap ((hswap C u).1 hu) (by
          intro h; apply hne; rw [← Sum.swap_swap u, h]; rfl)
        simpa using this)
    refine ⟨z.swap, fun u hu => ?_⟩
    have := hz u.swap ((hswap C _).2 (by simpa using hu))
    simpa using this

/-! ## Banks sets on `Fin n` -/

theorem not_inBanks {n : ℕ} (T : Tournament n) (v : Fin n)
    (h : ∀ C : Finset (Fin n), Tr (fun a b => T.beats a b = true) C → v ∈ C →
      (∀ u ∈ C, u ≠ v → T.beats v u = true) → ∃ z, ∀ u ∈ C, T.beats z u = true) :
    ¬ InBanks T v := by
  rintro ⟨S, ⟨hS, hmax⟩, hv, htop⟩
  obtain ⟨z, hz⟩ := h (Finset.univ.filter fun a => S a = true)
    (fun a ha b hb c hc => hS a b c (by simpa using ha) (by simpa using hb) (by simpa using hc))
    (by simpa using hv) (fun u hu => htop u (by simpa using hu))
  have hz' : ∀ u, S u = true → T.beats z u = true := fun u hu => hz u (by simpa using hu)
  have hirr : ∀ a, T.beats a a ≠ true := fun a => by rw [T.irrefl]; simp
  have hasym : ∀ a b, T.beats a b = true → T.beats b a ≠ true := by
    intro a b hab hba
    have hne : a ≠ b := by rintro rfl; exact hirr _ hab
    have := T.complete_asym a b hne
    rw [hab, hba] at this
    simp at this
  have hzS : S z = true := by
    refine hmax (fun a => S a || decide (a = z)) ?_ (fun x hx => by simp [hx]) z (by simp)
    intro a b c ha hb hc hab hbc
    simp only [Bool.or_eq_true, decide_eq_true_eq] at ha hb hc
    rcases hb with hb | rfl
    · rcases hc with hc | rfl
      · rcases ha with ha | rfl
        · exact hS a b c ha hb hc hab hbc
        · exact hz' c hc
      · exact absurd hbc (hasym _ _ (hz' b hb))
    · rcases ha with ha | rfl
      · exact absurd hab (hasym _ _ (hz' a ha))
      · exact absurd hab (hirr _)
  exact hirr z (hz' z hzS)

theorem tour_of {n : ℕ} (T : Tournament n) : Tour (fun a b => T.beats a b = true) := by
  refine ⟨fun a => by simp [T.irrefl], fun a b hne => ?_⟩
  have := T.complete_asym a b hne
  simp [this]

theorem banks_nonempty {n : ℕ} (T : Tournament n) (v0 : Fin n) : ∃ v, InBanks T v := by
  classical
  let F := (Finset.univ : Finset (Finset (Fin n))).filter (Tr (fun a b => T.beats a b = true))
  have hone : {v0} ∈ F := by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    intro a ha b hb c hc hab _
    rw [Finset.mem_singleton] at ha hb
    rw [ha, hb] at hab
    exact absurd hab ((tour_of T).1 v0)
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image F Finset.card ⟨_, hone⟩
  have hMt : Tr (fun a b => T.beats a b = true) M := by simpa [F] using hM
  have hMne : M.Nonempty := by
    have := hmax _ hone
    rw [Finset.card_singleton] at this
    exact Finset.card_pos.1 this
  obtain ⟨p, hp, hpt⟩ := exists_top (tour_of T) M hMt hMne
  refine ⟨p, fun a => decide (a ∈ M), ⟨?_, ?_⟩, by simpa using hp, fun u hu => hpt u (by simpa using hu)⟩
  · intro a b c ha hb hc
    exact hMt a (by simpa using ha) b (by simpa using hb) c (by simpa using hc)
  · intro S' hS' hsub x hx
    have h1 : (Finset.univ.filter fun a => S' a = true) ∈ F := by
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      intro a ha b hb c hc
      exact hS' a b c (by simpa using ha) (by simpa using hb) (by simpa using hc)
    have h2 : M ⊆ Finset.univ.filter fun a => S' a = true := by
      intro a ha
      simpa using hsub a (by simpa using ha)
    have h3 := Finset.eq_of_subset_of_card_le h2 (hmax _ h1)
    have : x ∈ M := by rw [h3]; simpa using hx
    simpa using this

/-- Tournament form: `BA(T)` avoids `Q`, `BA(T')` lies in `Q`, and no arc from outside `Q` into `Q`
is reversed. -/
theorem two_tournaments : ∃ (n : ℕ) (T T' : Tournament n) (Q : Fin n → Prop), 0 < n ∧
    (∀ v, InBanks T v → ¬ Q v) ∧ (∀ v, InBanks T' v → Q v) ∧
    ∀ x y, ¬ Q x → Q y → T.beats x y = true → T'.beats x y = true := by
  classical
  obtain ⟨X, Y, _, _, _, _, T, T', ⟨x0⟩, hT, hT', hmon, hd, hd'⟩ := core
  let e := Fintype.equivFin (X ⊕ Y)
  let mk : (r : X ⊕ Y → X ⊕ Y → Prop) → Tour r → Tournament (Fintype.card (X ⊕ Y)) := fun r hr =>
    { beats := fun a b => decide (r (e.symm a) (e.symm b))
      irrefl := fun v => by simpa using hr.1 _
      complete_asym := fun u v hne => by
        have := hr.2 (e.symm u) (e.symm v) (fun h => hne (e.symm.injective h))
        by_cases h : r (e.symm v) (e.symm u) <;> simp [h, this] }
  have key : ∀ (r) (hr : Tour r) (v : X ⊕ Y),
      (∀ C, Tr r C → v ∈ C → (∀ u ∈ C, u ≠ v → r v u) → ∃ z, ∀ u ∈ C, r z u) →
      ¬ InBanks (mk r hr) (e v) := by
    intro r hr v h
    apply not_inBanks
    intro C hC hv htop
    have hm : ∀ u, u ∈ C.map e.symm.toEmbedding ↔ e u ∈ C := by
      intro u; rw [Finset.mem_map_equiv]; rfl
    obtain ⟨z, hz⟩ := h (C.map e.symm.toEmbedding)
      (by
        intro a ha b hb c hc hab hbc
        have := hC (e a) ((hm a).1 ha) (e b) ((hm b).1 hb) (e c) ((hm c).1 hc)
        simp only [mk, Equiv.symm_apply_apply, decide_eq_true_eq] at this
        exact this hab hbc)
      ((hm v).2 hv)
      (by
        intro u hu hne
        have := htop (e u) ((hm u).1 hu) (fun h => hne (e.injective h))
        simpa [mk] using this)
    refine ⟨e z, fun u hu => ?_⟩
    have := hz (e.symm u) ((hm _).2 (by simpa using hu))
    simpa [mk] using this
  refine ⟨_, mk T hT, mk T' hT', fun a => (e.symm a).isRight = true, ?_, ?_, ?_, ?_⟩
  · exact Fintype.card_pos_iff.2 ⟨.inl x0⟩
  · intro v hv hQ
    obtain ⟨y, hy⟩ := Sum.isRight_iff.1 hQ
    refine key T hT (.inr y) (fun C hC => hd C hC y) ?_
    rw [← hy]; simpa using hv
  · intro v hv
    by_contra hQ
    rcases hx : e.symm v with x | y
    · refine key T' hT' (.inl x) (fun C hC => hd' C hC x) ?_
      rw [← hx]; simpa using hv
    · exact hQ (by rw [hx]; rfl)
  · intro a b ha hb hab
    simp only [mk, decide_eq_true_eq] at hab ⊢
    rcases hx : e.symm a with x | x
    · rcases hy : e.symm b with y | y
      · rw [hy] at hb; simp at hb
      · rw [hx, hy] at hab; exact hmon x y hab
    · exact absurd (by rw [hx]; rfl : (e.symm a).isRight = true) ha

/-! ## Voters -/

theorem exists_ranking {n : ℕ} (κ : Fin n → ℕ) (hκ : Function.Injective κ) :
    ∃ P : Ranking n, ∀ a b, P.pos a < P.pos b ↔ κ a < κ b := by
  have hlt : ∀ a, (Finset.univ.filter fun c => κ c < κ a).card < n := by
    intro a
    have : (Finset.univ.filter fun c => κ c < κ a) ⊂ Finset.univ := by
      rw [Finset.ssubset_univ_iff]
      intro h
      have : a ∈ Finset.univ.filter fun c => κ c < κ a := by rw [h]; simp
      simp at this
    simpa using Finset.card_lt_card this
  have hmono : ∀ a b, κ a < κ b → (Finset.univ.filter fun c => κ c < κ a).card <
      (Finset.univ.filter fun c => κ c < κ b).card := by
    intro a b hab
    apply Finset.card_lt_card
    refine ⟨fun c hc => ?_, fun h => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      exact hc.trans hab
    · have := h (show a ∈ _ by simpa using hab)
      simp at this
  refine ⟨⟨fun a => ⟨_, hlt a⟩, fun a b hab => ?_⟩, fun a b => ⟨fun h => ?_, fun h => hmono a b h⟩⟩
  · by_contra hne
    have h1 := Fin.ext_iff.1 hab
    rcases lt_or_gt_of_ne (fun h => hne (hκ h)) with h | h
    · exact absurd h1 (hmono _ _ h).ne
    · exact absurd h1 (hmono _ _ h).ne'
  · by_contra hle
    rcases (not_lt.1 hle).lt_or_eq with h' | h'
    · exact absurd (Fin.lt_def.1 h) (hmono _ _ h').not_gt
    · rw [hκ h'] at h; exact lt_irrefl _ h

/-- `+1` if `P` prefers `a` to `b`, `-1` if it prefers `b` to `a`. -/
def sg {n : ℕ} (P : Ranking n) (a b : Fin n) : ℤ :=
  (if P.pos a < P.pos b then 1 else 0) - (if P.pos b < P.pos a then 1 else 0)

def mar {n : ℕ} (R : List (Ranking n)) (a b : Fin n) : ℤ := (R.map fun P => sg P a b).sum

theorem mar_eq {n : ℕ} (R : List (Ranking n)) (a b : Fin n) :
    mar R a b = (voteCount R a b : ℤ) - voteCount R b a := by
  induction R with
  | nil => simp [mar, voteCount]
  | cons P R ih =>
    have h1 : mar (P :: R) a b = sg P a b + mar R a b := by simp [mar]
    have h2 : ∀ c d, (voteCount (P :: R) c d : ℤ) =
        (if P.pos c < P.pos d then 1 else 0) + voteCount R c d := by
      intro c d
      by_cases h : P.pos c < P.pos d <;> simp [voteCount, h] <;> ring
    rw [h1, h2, h2, ih, sg]; ring

/-- `T` as a matrix of signs. -/
def sT {n : ℕ} (T : Tournament n) (a b : Fin n) : ℤ :=
  (if T.beats a b = true then 1 else 0) - (if T.beats b a = true then 1 else 0)

theorem majority_of_mar {n : ℕ} (R : List (Ranking n)) (T : Tournament n)
    (h : ∀ a b, mar R a b = sT T a b) : MajorityTournamentOf R T := by
  intro a b
  have h1 := h a b
  rw [mar_eq, sT] at h1
  by_cases hab : a = b
  · subst hab; simp [T.irrefl]
  · have h2 := T.complete_asym a b hab
    cases h3 : T.beats b a <;> rw [h3] at h2 <;> simp [h2, h3] at h1 ⊢ <;> omega

/-- The unit change of margins on the pair `p`. -/
def dl {n : ℕ} (p : Fin n × Fin n) (a b : Fin n) : ℤ :=
  (if (a, b) = p then 1 else 0) - (if (b, a) = p then 1 else 0)

theorem sum_dl {n : ℕ} (F : Finset (Fin n × Fin n)) (a b : Fin n) :
    ∑ p ∈ F, dl p a b = (if (a, b) ∈ F then 1 else 0) - (if (b, a) ∈ F then 1 else 0) := by
  simp only [dl, Finset.sum_sub_distrib, Finset.sum_ite_eq]

theorem exists_rev {n : ℕ} (P : Ranking n) : ∃ P' : Ranking n, ∀ a b, sg P' a b = - sg P a b := by
  obtain ⟨P', h⟩ := exists_ranking (fun a => n - (P.pos a).val) (by
    intro a b hab
    have h1 := (P.pos a).isLt
    have h2 := (P.pos b).isLt
    dsimp only at hab
    exact P.inj a b (Fin.ext (by omega)))
  refine ⟨P', fun a b => ?_⟩
  have h' : ∀ a b, P'.pos a < P'.pos b ↔ P.pos b < P.pos a := by
    intro a b
    have h1 := (P.pos a).isLt
    have h2 := (P.pos b).isLt
    rw [h, Fin.lt_def]; omega
  simp only [sg, h']; ring

/-- McGarvey: two voters who cancel out except on one pair. -/
theorem exists_mcgarvey {n : ℕ} (u v : Fin n) (huv : u ≠ v) :
    ∃ P P' : Ranking n, ∀ a b, sg P a b + sg P' a b = 2 * dl (u, v) a b := by
  have huv' : u.val ≠ v.val := fun h => huv (Fin.ext h)
  obtain ⟨P, h⟩ := exists_ranking
    (fun a : Fin n => if a.val = u.val then 0 else if a.val = v.val then 1 else a.val + 2) (by
      intro a b hab
      dsimp only at hab
      apply Fin.ext
      split_ifs at hab <;> omega)
  obtain ⟨P', h'⟩ := exists_ranking
    (fun a : Fin n => if a.val = u.val then n else if a.val = v.val then n + 1 else n - 1 - a.val) (by
      intro a b hab
      dsimp only at hab
      have h1 := a.isLt
      have h2 := b.isLt
      apply Fin.ext
      split_ifs at hab <;> omega)
  refine ⟨P, P', fun a b => ?_⟩
  have h1 := a.isLt
  have h2 := b.isLt
  simp only [sg, dl, h, h', Prod.mk.injEq, Fin.ext_iff]
  split_ifs <;> omega

/-- A liar for the pair `(u, v)`: ranks `Q` above the rest and `u` directly above `v`, and lies by
swapping the two. -/
theorem exists_liar {n : ℕ} (Q : Fin n → Prop) (u v : Fin n) (huv : u ≠ v) (hQ : Q v → Q u) :
    ∃ P P' : Ranking n, (∀ y x, Q y → ¬ Q x → P.pos y < P.pos x) ∧
      ∀ a b, sg P' a b = sg P a b - 2 * dl (u, v) a b := by
  classical
  have huv' : u.val ≠ v.val := fun h => huv (Fin.ext h)
  let o : Fin n → ℕ := fun a => if Q a then (if Q v then 3 * n + a.val else a.val) else 4 * n + a.val
  have ho : ∀ a, (o a < n ∨ 3 * n ≤ o a) := by
    intro a
    have := a.isLt
    simp only [o]; split_ifs <;> omega
  have hoi : ∀ a b, o a = o b → a.val = b.val := by
    intro a b hab
    have := a.isLt
    have := b.isLt
    simp only [o] at hab
    split_ifs at hab <;> omega
  obtain ⟨P, h⟩ := exists_ranking
    (fun a : Fin n => if a.val = u.val then n else if a.val = v.val then n + 1 else
      if o a < n then o a else o a + 2) (by
      intro a b hab
      dsimp only at hab
      have h1 := ho a
      have h2 := ho b
      have h3 := hoi a b
      have h4 := a.isLt
      apply Fin.ext
      split_ifs at hab <;> omega)
  obtain ⟨P', h'⟩ := exists_ranking
    (fun a : Fin n => if a.val = u.val then n + 1 else if a.val = v.val then n else
      if o a < n then o a else o a + 2) (by
      intro a b hab
      dsimp only at hab
      have h1 := ho a
      have h2 := ho b
      have h3 := hoi a b
      have h4 := a.isLt
      apply Fin.ext
      split_ifs at hab <;> omega)
  refine ⟨P, P', fun y x hy hx => ?_, fun a b => ?_⟩
  · rw [h]
    have h1 := y.isLt
    have h2 := x.isLt
    have hox : o x = 4 * n + x.val := by simp [o, hx]
    have hoy : o y = if Q v then 3 * n + y.val else y.val := by simp [o, hy]
    have hyx : y.val ≠ x.val := fun h => hx (Fin.ext h ▸ hy)
    by_cases hv : Q v
    · have hxu : x.val ≠ u.val := fun h => hx (Fin.ext h ▸ hQ hv)
      have hxv : x.val ≠ v.val := fun h => hx (Fin.ext h ▸ hv)
      rw [ite_eq_left hv] at hoy
      rw [hox, hoy]
      split_ifs <;> omega
    · have hyv : y.val ≠ v.val := fun h => hv (Fin.ext h ▸ hy)
      rw [ite_eq_right hv] at hoy
      rw [hox, hoy]
      split_ifs <;> omega
  · have h1 := a.isLt
    have h2 := ho a
    have h3 := ho b
    simp only [sg, dl, h, h', Prod.mk.injEq, Fin.ext_iff]
    by_cases a1 : a.val = u.val <;> by_cases a2 : a.val = v.val <;>
      by_cases b1 : b.val = u.val <;> by_cases b2 : b.val = v.val <;>
      simp only [a1, a2, b1, b2, ite_true, ite_false, huv', huv'.symm, and_true, and_false] <;> split_ifs <;> omega

/-- The honest ballots are `G ++ H` and the group `G` votes `G'` instead. After the lie every
winner is, for every member of the group, strictly better than every honest winner. -/
theorem banks_group_manipulable_strong :
    ∃ (n : Nat) (G G' H : List (Ranking n)) (T T' : Tournament n),
      G ≠ [] ∧ G'.length = G.length ∧ (G ++ H).length % 2 = 1 ∧
      MajorityTournamentOf (G ++ H) T ∧ MajorityTournamentOf (G' ++ H) T' ∧
      (∃ x, InBanks T x) ∧ (∃ y, InBanks T' y) ∧
      ∀ P ∈ G, ∀ y x, InBanks T' y → InBanks T x → P.pos y < P.pos x := by
  classical
  obtain ⟨n, T, T', Q, hn, hB, hB', hmon⟩ := two_tournaments
  have hne : ∀ (S : Tournament n) u v, S.beats u v = true → u ≠ v := by
    rintro S u v h rfl; rw [S.irrefl] at h; simp at h
  -- reversed arcs
  let F : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p => T.beats p.1 p.2 = true ∧ T'.beats p.2 p.1 = true
  have liar : ∀ p : Fin n × Fin n, ∃ PP : Ranking n × Ranking n, p ∈ F →
      (∀ y x, Q y → ¬ Q x → PP.1.pos y < PP.1.pos x) ∧
      ∀ a b, sg PP.2 a b = sg PP.1 a b - 2 * dl p a b := by
    intro p
    by_cases hp : p ∈ F
    · have hp' : T.beats p.1 p.2 = true ∧ T'.beats p.2 p.1 = true := by simpa [F] using hp
      obtain ⟨P, P', h1, h2⟩ := exists_liar Q p.1 p.2 (hne T _ _ hp'.1) (by
        intro hv
        by_contra hu
        exact (tour_of T').asymm hp'.2 (hmon _ _ hu hv hp'.1))
      exact ⟨(P, P'), fun _ => ⟨h1, h2⟩⟩
    · exact ⟨(⟨id, fun _ _ h => h⟩, ⟨id, fun _ _ h => h⟩), fun h => absurd h hp⟩
  choose L hL using liar
  choose rv hrv using (exists_rev (n := n))
  let Z : Ranking n := ⟨id, fun _ _ h => h⟩
  -- arcs on which the voter `Z` disagrees with `T`
  let E : Finset (Fin n × Fin n) := Finset.univ.filter fun p => T.beats p.1 p.2 = true ∧ p.2 < p.1
  have mc : ∀ p : Fin n × Fin n, ∃ PP : Ranking n × Ranking n, p ∈ E →
      ∀ a b, sg PP.1 a b + sg PP.2 a b = 2 * dl p a b := by
    intro p
    by_cases hp : p ∈ E
    · have hp' : T.beats p.1 p.2 = true ∧ p.2 < p.1 := by simpa [E] using hp
      obtain ⟨P, P', h⟩ := exists_mcgarvey p.1 p.2 (hne T _ _ hp'.1)
      exact ⟨(P, P'), fun _ => h⟩
    · exact ⟨(Z, Z), fun h => absurd h hp⟩
  choose K hK using mc
  let G := F.toList.map fun p => (L p).1
  let G' := F.toList.map fun p => (L p).2
  let H := (F.toList.map fun p => rv (L p).1) ++
    (Z :: ((E.toList.map fun p => (K p).1) ++ (E.toList.map fun p => (K p).2)))
  have msum : ∀ (S : Finset (Fin n × Fin n)) (f : Fin n × Fin n → Ranking n) a b,
      mar (S.toList.map f) a b = ∑ p ∈ S, sg (f p) a b := by
    intro S f a b
    simp only [mar, List.map_map]
    exact Finset.sum_map_toList S _
  have mapp : ∀ (R R' : List (Ranking n)) a b, mar (R ++ R') a b = mar R a b + mar R' a b := by
    intro R R' a b; simp [mar]
  have mcons : ∀ (P : Ranking n) (R : List (Ranking n)) a b,
      mar (P :: R) a b = sg P a b + mar R a b := by
    intro P R a b; simp [mar]
  have hH : ∀ a b, mar H a b = sT T a b - mar G a b := by
    intro a b
    have h1 : ∑ p ∈ F, sg (rv (L p).1) a b = - ∑ p ∈ F, sg (L p).1 a b := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun p _ => hrv _ a b
    have h2 : ∑ p ∈ E, sg (K p).1 a b + ∑ p ∈ E, sg (K p).2 a b =
        2 * ((if (a, b) ∈ E then 1 else 0) - (if (b, a) ∈ E then 1 else 0)) := by
      rw [← Finset.sum_add_distrib, ← sum_dl, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p hp => hK p hp a b
    have h3 : sg Z a b + 2 * ((if (a, b) ∈ E then 1 else 0) - (if (b, a) ∈ E then 1 else 0)) =
        sT T a b := by
      simp only [sg, sT, Z, id, E, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases lt_trichotomy a b with h | h | h
      · have h4 := T.complete_asym a b h.ne
        cases h5 : T.beats b a <;> rw [h5] at h4 <;> simp [h4, h, h.not_gt]
      · subst h; simp
      · have h4 := T.complete_asym a b h.ne'
        cases h5 : T.beats b a <;> rw [h5] at h4 <;> simp [h4, h, h.not_gt]
    simp only [H, G, mapp, mcons, msum]
    rw [h1, h2, ← h3]; ring
  have hG' : ∀ a b, mar G' a b = mar G a b + (sT T' a b - sT T a b) := by
    intro a b
    have h1 : mar G' a b = mar G a b -
        2 * ((if (a, b) ∈ F then 1 else 0) - (if (b, a) ∈ F then 1 else 0)) := by
      simp only [G, G', msum]
      rw [← sum_dl, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p hp => (hL p hp).2 a b
    rw [h1]
    simp only [sT, F, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hab : a = b
    · subst hab; simp
    · have h4 := T.complete_asym a b hab
      have h5 := T'.complete_asym a b hab
      cases h6 : T.beats b a <;> cases h7 : T'.beats b a <;> rw [h6] at h4 <;> rw [h7] at h5 <;>
        simp [h4, h5] <;> ring
  have hne1 := banks_nonempty T ⟨0, hn⟩
  have hne2 := banks_nonempty T' ⟨0, hn⟩
  refine ⟨n, G, G', H, T, T', ?_, by simp [G, G'], ?_, ?_, ?_, hne1, hne2, ?_⟩
  · intro h0
    have hF : F = ∅ := by simpa [G] using h0
    have hTT : ∀ a b, T.beats a b = true → T'.beats a b = true := by
      intro a b hab
      by_contra h
      have h1 := ((tour_of T').total (hne T a b hab)).resolve_left h
      have : (a, b) ∈ F := by simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hab, h1⟩
      rw [hF] at this; simp at this
    have hb : T.beats = T'.beats := by
      funext a b
      by_cases hab : a = b
      · subst hab; rw [T.irrefl, T'.irrefl]
      · cases h : T.beats a b
        · have h1 := ((tour_of T).total hab).resolve_left (by simp [h])
          have h2 := T'.complete_asym a b hab
          rw [hTT _ _ h1] at h2
          simpa using h2.symm
        · exact (hTT _ _ h).symm
    have hTe : T = T' := by
      cases T; cases T'; simp only at hb; subst hb; rfl
    obtain ⟨v, hv⟩ := hne1
    exact hB v hv (hB' v (hTe ▸ hv))
  · simp only [G, H, List.length_append, List.length_map, List.length_cons]; omega
  · exact majority_of_mar _ _ fun a b => by rw [mapp, hH]; ring
  · exact majority_of_mar _ _ fun a b => by rw [mapp, hH, hG']; ring
  · intro P hP y x hy hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hP
    exact (hL p (Finset.mem_toList.1 hp)).1 y x (hB' y hy) (hB x hx)

/-- The Banks set is not group-strategyproof for Kelly's extension, with strict preferences and an
odd number of voters. -/
theorem banks_group_manipulable :
    ∃ (n : Nat) (G G' H : List (Ranking n)) (T T' : Tournament n),
      G ≠ [] ∧ G'.length = G.length ∧ (G ++ H).length % 2 = 1 ∧
      MajorityTournamentOf (G ++ H) T ∧ MajorityTournamentOf (G' ++ H) T' ∧
      ∀ P ∈ G, KellyDominates P (InBanks T') (InBanks T) := by
  obtain ⟨n, G, G', H, T, T', h1, h2, h3, h4, h5, ⟨x, hx⟩, ⟨y, hy⟩, h⟩ :=
    banks_group_manipulable_strong
  exact ⟨n, G, G', H, T, T', h1, h2, h3, h4, h5, fun P hP =>
    ⟨fun y x hy hx => Or.inr (h P hP y x hy hx), y, x, hy, hx, h P hP y x hy hx⟩⟩

end BanksGroup
