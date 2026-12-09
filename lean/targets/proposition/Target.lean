import Mathlib

def GilmanCirculantRatio.outDegree {n : ℕ} (E : Fin n → Fin n → Prop)
    [DecidableRel E] (i : Fin n) : ℕ :=
  (Finset.univ.filter (E i)).card

def GilmanCirculantRatio.Orients {n : ℕ} (G : SimpleGraph (Fin n))
    (E : Fin n → Fin n → Prop) : Prop :=
  (∀ i j, G.Adj i j ↔ E i j ∨ E j i) ∧ (∀ i j, E i j → ¬ E j i)

def GilmanCirculantRatio.Balanced {n : ℕ} (E : Fin n → Fin n → Prop)
    [DecidableRel E] : Prop :=
  ∀ i, GilmanCirculantRatio.outDegree E i =
    GilmanCirculantRatio.outDegree (fun j k => E k j) i

/-- A balanced assignment of one direction to every edge. -/
structure GilmanCirculantRatio.EulerianOrientation {n : ℕ} (G : SimpleGraph (Fin n)) where
  arc : Fin n → Fin n → Bool
  orients : GilmanCirculantRatio.Orients G (fun i j => arc i j = true)
  balanced : GilmanCirculantRatio.Balanced (fun i j => arc i j = true)

instance {n : ℕ} (G : SimpleGraph (Fin n)) :
    Finite (GilmanCirculantRatio.EulerianOrientation G) :=
  Finite.of_injective GilmanCirculantRatio.EulerianOrientation.arc (by
    rintro ⟨a, ha, ba⟩ ⟨b, hb, bb⟩ h
    cases h
    rfl)

noncomputable instance {n : ℕ} (G : SimpleGraph (Fin n)) :
    Fintype (GilmanCirculantRatio.EulerianOrientation G) :=
  Fintype.ofFinite _

/-- The undirected simple circulant with steps ±1, ±2 and ±3. -/
def GilmanCirculantRatio.circulant (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun i j =>
    j.val = (i.val + 1) % n ∨ j.val = (i.val + 2) % n ∨ j.val = (i.val + 3) % n)

def GilmanCirculantRatio.underlying {α : Type*} (F : Finset (α × α)) : SimpleGraph α :=
  SimpleGraph.fromRel (fun i j => (i, j) ∈ F)

/-- Store each tree edge with its parent first and its child second. -/
def GilmanCirculantRatio.Rooted {α : Type*} (r : α) (F : Finset (α × α)) : Prop :=
  (∀ edge ∈ F, edge.1 ≠ edge.2) ∧ (GilmanCirculantRatio.underlying F).IsAcyclic ∧
  (∀ v, (GilmanCirculantRatio.underlying F).Reachable v r) ∧
  (∀ i j, (i, j) ∈ F →
    (GilmanCirculantRatio.underlying F).dist r i < (GilmanCirculantRatio.underlying F).dist r j)

/-- Count spanning trees whose directed edges all point toward the root. -/
noncomputable def GilmanCirculantRatio.count {n : ℕ} {G : SimpleGraph (Fin n)}
    (r : Fin n) (O : GilmanCirculantRatio.EulerianOrientation G) : ℕ :=
  Nat.card {F : Finset (Fin n × Fin n) //
    GilmanCirculantRatio.Rooted r F ∧ ∀ edge ∈ F, O.arc edge.2 edge.1 = true}

/-- The largest value divided by the smallest value on a finite inhabited domain. -/
noncomputable def GilmanCirculantRatio.extremaRatio {α : Type*} [Fintype α]
    [Nonempty α] (f : α → ℕ) : ℚ :=
  let values := Finset.univ.image f
  have h : values.Nonempty := Finset.univ_nonempty.image f
  (values.max' h : ℚ) / (values.min' h : ℚ)

/-- The pointwise extremality claim in Gilman's Question 4.5. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (hn : 7 ≤ n) (G : SimpleGraph (Fin n)),
    G.Connected → (∀ i, Even (Nat.card {j // G.Adj i j})) →
    ∀ (hG : Nonempty (GilmanCirculantRatio.EulerianOrientation G))
      (hC : Nonempty (GilmanCirculantRatio.EulerianOrientation (GilmanCirculantRatio.circulant n))),
      letI : Nonempty (GilmanCirculantRatio.EulerianOrientation G) := hG
      letI : Nonempty (GilmanCirculantRatio.EulerianOrientation (GilmanCirculantRatio.circulant n)) := hC
      let r : Fin n := ⟨0, by omega⟩
      GilmanCirculantRatio.extremaRatio (GilmanCirculantRatio.count (G := G) r) ≤
        GilmanCirculantRatio.extremaRatio
          (GilmanCirculantRatio.count (G := GilmanCirculantRatio.circulant n) r)
