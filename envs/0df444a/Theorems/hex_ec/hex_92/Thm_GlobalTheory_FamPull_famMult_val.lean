-- Prove2me | Theorems.hex_ec.hex_92.Thm_GlobalTheory_FamPull_famMult_val
-- name    : GlobalTheory.FamPull.famMult_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:18:51.172745+00:00
-- url     : https://prove2.me/theorems/ec92c77f-43d4-526e-92fb-1a51230f9bc9
-- title:
--   Fam Pull: fam Mult val
-- statement:
--   The Fam Pull construction uses the fam Mult val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecScalOneVal.lean#L64-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecScalOneVal.lean#L64-L94

import Mathlib
import Definitions.hex_8f.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabExt
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsFibreIso
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_36.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnivIdentity
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_93.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecScalOneVal
import Theorems.hex_ab.hex_21.Thm_GlobalTheory_BoxFamily_famMult_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FamPull
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PsiEvenPull (proj)
open GlobalTheory.ArcPull
open scoped CategoryTheory.Obj
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {φ : R →+* R'} {D : DegPre R}
  {D' : DegPre R'} {hD : IsPullDeg φ D D'} {F : Type} [Field F] [Algebra (FractionRing R) F]
  [Algebra (FractionRing R') F]

theorem GlobalTheory.FamPull.famMult_val (hF : Compat φ F) (k : ℕ) (mu α : D'.X) (y : Sp F) (J J') (hJ : Good D.P.L y J)
    (hJ' : Good D'.P.L y J') : vS (DegPre.famMult D F k (hD.xe mu) (hD.xe α)) y J =
      (om hD.w y J J' (cP D' _ α * cP D' (TF (R := R') F) mu).left)⁻¹ * om hD.w y J J' (cP D' (TF (R := R') F) α).left *
        om hD.w y J J' (cP D' (TF (R := R') F) mu).left * (om hD.w y J J' (1 : TF (R := R') F ⟶ D'.P.A).left)⁻¹ *
        (om hD.w y J J' (1 : TF (R := R') F ⟶ D'.P.A).left ^ k *
          (om hD.w y J J' (cP D' (TF (R := R') F) mu).left ^ k)⁻¹) * vS (DegPre.famMult D' F k mu α) y J' := by sorry
