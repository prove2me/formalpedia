-- Prove2me | Theorems.hex_e1.hex_66.Thm_Formalism_MainNotions_SumRepresentations_weil_deligne_clause_of_decomposition
-- name    : Formalism.MainNotions.SumRepresentations.weil_deligne_clause_of_decomposition
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:22:36.263077+00:00
-- url     : https://prove2.me/theorems/e1668238-8891-402b-9442-1290285555e6
-- title:
--   Sum Representations: weil deligne clause of decomposition
-- statement:
--   The Sum Representations construction uses the weil deligne clause of decomposition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L1121-L1143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L1121-L1143

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SumRepresentations
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal Topology
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) {i : N.Loc}
  (r : N.X i → (G H.E N.Om →* GL (Fin R.nV) (N.O i)))

theorem Formalism.MainNotions.SumRepresentations.weil_deligne_clause_of_decomposition (A : NAut N) (hT : At.TieGal N A) (hG1 : At.G1 N i r) (w : PlE H)
    (hw : w ∉ placesOver H.E (N.l i))
    (hcont : ∀ x, At.ContQ N i (mapRep (iotaOQ N A i) (r x)))
    (hwd : ∀ x, ∃ p q : A.LP w, A.wdOf i (mapRep (iotaOQ N A i) (r x)) w = A.lpSum p q ∧ A.lpDim q = R.t ∧
      A.mono0 q ∧ ∀ σ ∈ Ine (F := H.E) (N.plOm.1 w),
        A.inePol q σ = (X - C (iotaO N A i (chi1 N i σ))) ^ R.t)
    (hmult : ∀ x, (((redRep N i (r x) (N.gam0 i w) : GL _ _) :
        Matrix (Fin R.nV) (Fin R.nV) (IsLocalRing.ResidueField (N.O i))).charpoly).rootMultiplicity
      (IsLocalRing.residue (N.O i) (chi1 N i (N.gam0 i w))) = R.t) :
    ∃ Pp : Polynomial (N.T i),
      IsUnit (Pp.eval (algebraMap (N.O i) (N.T i) (chi1 N i (N.gam0 i w)))) ∧
      ∀ x, ∀ γ ∈ Ine (F := H.E) (N.plOm.1 w),
        Polynomial.aeval ((r x (N.gam0 i w) : GL _ _) : Matrix (Fin R.nV) (Fin R.nV) (N.O i))
            (Pp.map ((Pi.evalRingHom (fun _ : N.X i => N.O i) x).comp (N.T i).val.toRingHom)) *
          (((r x γ : GL _ _) : Matrix (Fin R.nV) (Fin R.nV) (N.O i)) - chi1 N i γ • 1) = 0 := by sorry
