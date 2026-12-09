-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22
import Target
import D5.S3.Combinatorics.Graph.Eulerian.CirculantArborescenceRatioRefutation

open D5.S3.Combinatorics.Graph.Eulerian.CirculantArborescenceRatioRefutation
open D5.S3.Combinatorics.Graph.Eulerian.InwardArborescence (InArborescence)

private def orientationEquiv {n : ℕ} (G : SimpleGraph (Fin n)) :
    EulerianOrientation G ≃ GilmanCirculantRatio.EulerianOrientation G where
  toFun O := ⟨O.arc, O.orients, O.balanced⟩
  invFun O := ⟨O.arc, O.orients, O.balanced⟩
  left_inv := by
    rintro ⟨arc, ho, hb⟩
    rfl
  right_inv := by
    rintro ⟨arc, ho, hb⟩
    rfl

private theorem localRatio_eq {n : ℕ} {G : SimpleGraph (Fin n)}
    [Nonempty (EulerianOrientation G)] [Nonempty (GilmanCirculantRatio.EulerianOrientation G)]
    (r : Fin n) :
    GilmanCirculantRatio.extremaRatio (GilmanCirculantRatio.count (G := G) r) =
      extremaRatio (count (G := G) r) := by
  let e := orientationEquiv G
  have hCount (O : EulerianOrientation G) : GilmanCirculantRatio.count r (e O) = count r O := by
    change Nat.card (InArborescence (fun i j => O.arc i j = true) r) = _
    exact Nat.card_eq_fintype_card
  let f := GilmanCirculantRatio.count (G := G) r
  let g := count (G := G) r
  have hValues : Finset.univ.image f = Finset.univ.image g := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨O, hO⟩
      refine ⟨e.symm O, ?_⟩
      have he := hCount (e.symm O)
      rw [e.apply_symm_apply] at he
      exact he.symm.trans hO
    · rintro ⟨O, hO⟩
      exact ⟨e O, (hCount O).trans hO⟩
  have hInhabitedValues :
      (⟨Finset.univ.image f, Finset.univ_nonempty.image f⟩ : {s : Finset ℕ // s.Nonempty}) =
        ⟨Finset.univ.image g, Finset.univ_nonempty.image g⟩ :=
    Subtype.ext hValues
  exact congrArg (fun s : {s : Finset ℕ // s.Nonempty} =>
    (s.val.max' s.property : ℚ) / (s.val.min' s.property : ℚ)) hInhabitedValues

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply result
  intro n hn G hConn hEven hG
  letI : Nonempty (EulerianOrientation G) := hG
  letI : Fact (7 ≤ n) := ⟨hn⟩
  letI hLocalG : Nonempty (GilmanCirculantRatio.EulerianOrientation G) :=
    hG.elim (fun O => ⟨orientationEquiv G O⟩)
  letI hLocalC : Nonempty (GilmanCirculantRatio.EulerianOrientation (circulant n)) :=
    ⟨orientationEquiv (circulant n) (positiveOrientation hn)⟩
  let r : Fin n := ⟨0, by omega⟩
  change extremaRatio (count (G := G) r) ≤ extremaRatio (count (G := circulant n) r)
  rw [← localRatio_eq (G := G) r, ← localRatio_eq (G := circulant n) r]
  exact h n hn G hConn hEven hLocalG hLocalC
