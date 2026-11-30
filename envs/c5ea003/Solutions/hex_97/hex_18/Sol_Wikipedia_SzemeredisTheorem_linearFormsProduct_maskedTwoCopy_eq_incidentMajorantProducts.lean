-- Prove2me | solution 1 for Wikipedia.SzemeredisTheorem.linearFormsProduct_maskedTwoCopy_eq_incidentMajorantProducts
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-14T10:54:18.73283+00:00
-- url     : https://prove2.me/submissions/136417f4-6171-4ffa-8ffa-034aa565c3aa

/- Mechanically transplanted from https://github.com/plby/lean-proofs.git at 8822f7ddef30fadbd92e1c6ab4ed897af356af5e. Original scopes and proof bytes are oracle-derived. -/
import Definitions.hex_bb.hex_d8.Def_GreenTaoPort_Wikipedia_GreenTao_LinearForms_Condition
import Definitions.hex_15.hex_81.Def_GreenTaoPort_Wikipedia_GreenTao_LinearForms_Independence
import Definitions.hex_72.hex_d6.Def_GreenTaoPort_Wikipedia_GreenTao_Transference_BoxNorm
import Definitions.hex_5d.hex_ab.Def_GreenTaoPort_Wikipedia_GreenTao_Transference_Densification
import Definitions.hex_ae.hex_1f.Def_GreenTaoPort_Wikipedia_GreenTao_Transference_FaceMoments
import Definitions.hex_91.hex_52.Def_GreenTaoPort_Wikipedia_GreenTao_Transference_ProjectedMajorantExpansion
import Definitions.hex_ac.hex_c7.Def_GreenTaoPort_Wikipedia_GreenTao_Transference_RecursiveRelativeSimplex
import Definitions.hex_53.hex_ae.Def_GreenTaoPort_Wikipedia_GreenTao_Transference_RelativeSimplexIteration
import Definitions.hex_bd.hex_01.Def_GreenTaoPort_Wikipedia_GreenTao_Transference_StrongLinearForms
import Definitions.hex_2c.hex_03.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_ArithmeticProgression_Count
import Definitions.hex_70.hex_1a.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Finite_Mean
import Definitions.hex_c8.hex_be.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_APCorrespondence
import Definitions.hex_1e.hex_6f.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Hypergraph_Simplex
import Definitions.hex_e0.hex_b5.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_LinearForms_Basic
import Definitions.hex_4a.hex_19.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Transference_APCut
import Definitions.hex_12.hex_ed.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Transference_CutDiscrepancy
import Definitions.hex_8a.hex_75.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Transference_CutTransport
import Definitions.hex_86.hex_f7.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Transference_GeneralizedConvolution
import Definitions.hex_b3.hex_ef.Def_GreenTaoPort_Wikipedia_SzemeredisTheorem_Transference_SimplexTelescoping
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic
import Theorems.hex_14.hex_22.Thm_Wikipedia_SzemeredisTheorem_apLinearForm_projectionVertex

set_option autoImplicit true
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

section



/-!
# The AP-simplex projected majorant

Fix a colour `j` of the canonical `(n + 1)`-colour arithmetic-progression
simplex.  A point of the distinguished `j`-edge is written canonically as
`y : Fin n → ZMod N`.  Inserting `a : ZMod N` at coordinate `j` produces a
full simplex point.  The projected majorant is

```
ν'_j(y) = 𝔼 a, ∏ t, ν(L_{j.succAbove t}(insertNth j a y)),
```

the conditional average of all incident majorant edges other than colour
`j`.

Its square uses two independent values of the eliminated coordinate while
sharing `y`.  These are exactly the one-copy and two-copy subproducts of the
CFZ linear-forms system which choose respectively the `false` vertex and the
`false`/`true` vertices at coordinate `j`, keeping every other doubled
coordinate at `false`.  The unused `true` copies of the coordinates in `y`
are removed by an explicit finite coordinate equivalence below.
-/

namespace Wikipedia.SzemeredisTheorem

open scoped BigOperators

/-! ## Projection geometry -/







/-- In canonical deleted-face coordinates, `apProjectionTuple` is
literally insertion of the eliminated coordinate. -/
theorem apProjectionTuple_eq_insertNth
    {n N : ℕ} (j : Fin (n + 1)) (b : Bool)
    (x : CubePoint (n + 1) N) :
    apProjectionTuple j b x =
      Fin.insertNth j (x j b)
        (fun t => x (j.succAbove t) false) := by
  apply (Fin.eq_insertNth_iff).2
  constructor
  · simp [apProjectionTuple]
  · funext t
    rw [Fin.removeNth_apply]
    simp [apProjectionTuple]

/-- The two selected vertices are distinct whenever the colour is not the
eliminated colour. -/
theorem apProjectionVertex_false_ne_true
    {k : ℕ} (j i : Fin k) (hij : i ≠ j) :
    apProjectionVertex j i false ≠
      apProjectionVertex j i true := by
  intro h
  let q : {q : Fin k // q ≠ i} := ⟨j, Ne.symm hij⟩
  have hq := congrFun h q
  simp [apProjectionVertex, q] at hq













/-! ## One-copy and two-copy selectors -/













/-! ## The finite coordinate equivalence -/



/-! ## Exact projected moment identities -/





/-! ## Linear forms imply projected-majorant moments -/



end Wikipedia.SzemeredisTheorem

end
/-!
# Mixed projected moments for recursive relative densification

After one colour has been densified, its majorant is the constant function
one.  At the next stage the projected majorant is therefore not the product
of a common `ν` on every incident colour: it is a mixed product, with `ν`
only on the colours which remain sparse and `1` on the colours already
densified.

This file closes that moment gap.  A Boolean mask records the remaining
sparse colours.  We expand the first and second moments of the corresponding
projected majorant as explicit subproducts of the original CFZ linear-forms
system.  Consequently one unchanged `HasLinearFormsCondition` supplies the
moment package for every recursive mask, and hence supplies the next
heterogeneous full-to-projected state transition.
-/
open Wikipedia.SzemeredisTheorem
open scoped BigOperators
/-! ## Majorants with previously densified colours set to one -/
/-! ## Masked CFZ selectors -/

open Wikipedia.SzemeredisTheorem in
/-- The masked two-copy CFZ subproduct is exactly the product of two active
incident majorant products sharing all non-eliminated coordinates. -/
theorem solution
    (n N : ℕ) (ν : ZMod N → ℝ)
    (active : Fin (n + 1) → Bool)
    (j : Fin (n + 1))
    (x : CubePoint (n + 1) N) :
    linearFormsProduct (n + 1) N ν
        (apMaskedProjectedTwoCopyExponent n active j) x =
      apMaskedIncidentMajorantProduct n N ν active j
          (x j false)
          (fun t => x (j.succAbove t) false) *
        apMaskedIncidentMajorantProduct n N ν active j
          (x j true)
          (fun t => x (j.succAbove t) false) := by
  classical
  unfold apMaskedIncidentMajorantProduct
  unfold apHeterogeneousIncidentProduct
  rw [linearFormsProduct, Fin.prod_univ_succAbove _ j]
  have hself :
      (∏ ω : DeletedCube (n + 1) j,
        if apMaskedProjectedTwoCopyExponent n active j j ω then
          ν (apLinearForm (n + 1) N j ω x)
        else 1) = 1 := by
    apply Fintype.prod_eq_one
    intro ω
    simp [apMaskedProjectedTwoCopyExponent]
  rw [hself, one_mul]
  calc
    (∏ t : Fin n,
        ∏ ω : DeletedCube (n + 1) (j.succAbove t),
          if apMaskedProjectedTwoCopyExponent n active j
              (j.succAbove t) ω then
            ν (apLinearForm (n + 1) N
              (j.succAbove t) ω x)
          else 1) =
        ∏ t : Fin n,
          (if active (j.succAbove t) then
            ν (apLinearForm (n + 1) N
              (j.succAbove t)
              (apProjectionVertex j
                (j.succAbove t) false) x)
          else 1) *
          (if active (j.succAbove t) then
            ν (apLinearForm (n + 1) N
              (j.succAbove t)
              (apProjectionVertex j
                (j.succAbove t) true) x)
          else 1) := by
      apply Fintype.prod_congr
      intro t
      cases hactive : active (j.succAbove t) with
      | false =>
          simp [apMaskedProjectedTwoCopyExponent,
            hactive, Fin.succAbove_ne]
      | true =>
          let v₀ :=
            apProjectionVertex j (j.succAbove t) false
          let v₁ :=
            apProjectionVertex j (j.succAbove t) true
          have hprod :
              (∏ ω : DeletedCube (n + 1) (j.succAbove t),
                if apMaskedProjectedTwoCopyExponent n active j
                    (j.succAbove t) ω then
                  ν (apLinearForm (n + 1) N
                    (j.succAbove t) ω x)
                else 1) =
              (if apMaskedProjectedTwoCopyExponent n active j
                  (j.succAbove t) v₀ then
                ν (apLinearForm (n + 1) N
                  (j.succAbove t) v₀ x)
              else 1) *
              (if apMaskedProjectedTwoCopyExponent n active j
                  (j.succAbove t) v₁ then
                ν (apLinearForm (n + 1) N
                  (j.succAbove t) v₁ x)
              else 1) := by
            apply Finset.prod_eq_mul
              (s := Finset.univ) v₀ v₁
            · exact apProjectionVertex_false_ne_true
                j (j.succAbove t) (Fin.succAbove_ne j t)
            · intro ω _ hω
              simp [apMaskedProjectedTwoCopyExponent,
                hactive, v₀, v₁, Fin.succAbove_ne,
                hω.1, hω.2]
            · simp
            · simp
          simpa [apMaskedProjectedTwoCopyExponent,
            hactive, v₀, v₁, Fin.succAbove_ne] using hprod
    _ =
        (∏ t : Fin n,
          if active (j.succAbove t) then
            ν (apLinearForm (n + 1) N
              (j.succAbove t)
              (apProjectionVertex j
                (j.succAbove t) false) x)
          else 1) *
        ∏ t : Fin n,
          if active (j.succAbove t) then
            ν (apLinearForm (n + 1) N
              (j.succAbove t)
              (apProjectionVertex j
                (j.succAbove t) true) x)
          else 1 :=
      Finset.prod_mul_distrib
    _ =
        (∏ t : Fin n,
          apMaskedFaceMajorant ν active
            (j.succAbove t)
            (apSimplexForm (n + 1) N (j.succAbove t)
              (deleteCoordinate
                (Fin.insertNth j (x j false)
                  (fun q => x (j.succAbove q) false))
                (j.succAbove t)))) *
        ∏ t : Fin n,
          apMaskedFaceMajorant ν active
            (j.succAbove t)
            (apSimplexForm (n + 1) N (j.succAbove t)
              (deleteCoordinate
                (Fin.insertNth j (x j true)
                  (fun q => x (j.succAbove q) false))
                (j.succAbove t))) := by
      apply congrArg₂ (· * ·)
      · apply Fintype.prod_congr
        intro t
        cases hactive : active (j.succAbove t) with
        | false =>
            simp [apMaskedFaceMajorant, hactive]
        | true =>
            have hform :=
              congrArg ν
                (apLinearForm_projectionVertex
                  j (j.succAbove t) false x)
            simpa [apMaskedFaceMajorant, hactive,
              apProjectionTuple_eq_insertNth] using hform
      · apply Fintype.prod_congr
        intro t
        cases hactive : active (j.succAbove t) with
        | false =>
            simp [apMaskedFaceMajorant, hactive]
        | true =>
            have hform :=
              congrArg ν
                (apLinearForm_projectionVertex
                  j (j.succAbove t) true x)
            simpa [apMaskedFaceMajorant, hactive,
              apProjectionTuple_eq_insertNth] using hform
