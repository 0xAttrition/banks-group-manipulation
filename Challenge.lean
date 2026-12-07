module

public import Mathlib

@[expose] public section

/-!
# A group of voters can manipulate the Banks set: statement

Same definitions and theorems as `Solution.lean`. Strict rankings, odd number of voters.
-/

namespace BanksGroup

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

/-- The honest ballots are `G ++ H` and the group `G` votes `G'` instead. After the lie every
winner is, for every member of the group, strictly better than every honest winner. -/
theorem banks_group_manipulable_strong :
    ∃ (n : Nat) (G G' H : List (Ranking n)) (T T' : Tournament n),
      G ≠ [] ∧ G'.length = G.length ∧ (G ++ H).length % 2 = 1 ∧
      MajorityTournamentOf (G ++ H) T ∧ MajorityTournamentOf (G' ++ H) T' ∧
      (∃ x, InBanks T x) ∧ (∃ y, InBanks T' y) ∧
      ∀ P ∈ G, ∀ y x, InBanks T' y → InBanks T x → P.pos y < P.pos x := by
  sorry

/-- The Banks set is not group-strategyproof for Kelly's extension, with strict preferences and an
odd number of voters. -/
theorem banks_group_manipulable :
    ∃ (n : Nat) (G G' H : List (Ranking n)) (T T' : Tournament n),
      G ≠ [] ∧ G'.length = G.length ∧ (G ++ H).length % 2 = 1 ∧
      MajorityTournamentOf (G ++ H) T ∧ MajorityTournamentOf (G' ++ H) T' ∧
      ∀ P ∈ G, KellyDominates P (InBanks T') (InBanks T) := by
  sorry

end BanksGroup
