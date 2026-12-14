-- Prove2me | Theorems.hex_f4.hex_bc.Thm_GlobalTheory_FamPull_secRel_down
-- name    : GlobalTheory.FamPull.secRel_down
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T09:57:42.826812+00:00
-- url     : https://prove2.me/theorems/f4bc2ec5-290c-5800-a35a-c568e0db3401
-- title:
--   Fam Pull: sec Rel down
-- statement:
--   The Fam Pull construction uses the sec Rel down property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecScalOneVal.lean#L112-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecScalOneVal.lean#L112-L169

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
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr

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
variable {κ : (DegPre.BF D' F).left ⟶ (DegPre.BF D F).left} {κ' : (DegPre.BF D F).left ⟶ (DegPre.BF D' F).left}
  (hκ : IsFibreIso hD κ κ')
include hκ

theorem GlobalTheory.FamPull.secRel_down (hF : Compat φ F) {k : ℕ} {α α₁ : D'.X} {β β₁ : D.X} (e : hD.xe α = β) (e₁ : hD.xe α₁ = β₁)
    {m' : TF (R := R') F ⟶ D'.P.A} {m : TF (R := R) F ⟶ D.P.A} (hm : m'.left ≫ proj hD = m.left)
    {tr' : DegPre.BF D' F ⟶ DegPre.BF D' F} {tr : DegPre.BF D F ⟶ DegPre.BF D F} (ht' : tr' = DegPre.trPt D' F m')
    (ht : tr = DegPre.trPt D F m) {s' s t' t} (hs : SecUp hD κ (k := k) (α := α) (β := β) s' s)
    (ht₁ : SecUp hD κ (k := k) (α := α₁) (β := β₁) t' t) {K K' : Type} [Fintype K] [Fintype K']
    {ψ : K → ((TF (R := R) F).left ⟶ D.P.A.left)} {ε : K → ℤ} {ψ' : K' → ((TF (R := R') F).left ⟶ D'.P.A.left)}
    {ε' : K' → ℤ} {v : LB.Gen (LB.LinComb D.P.L ψ ε)} {v' : LB.Gen (LB.LinComb D'.P.L ψ' ε')}
    (hv : ∀ (y : Sp F) J J', Good D.P.L y J → Good D'.P.L y J' → vS v y J =
      (om hD.w y J J' (cP D' _ α * m').left)⁻¹ * om hD.w y J J' (cP D' (TF (R := R') F) α).left * om hD.w y J J' m'.left *
        (om hD.w y J J' (1 : TF (R := R') F ⟶ D'.P.A).left)⁻¹ *
        (om hD.w y J J' (1 : TF (R := R') F ⟶ D'.P.A).left ^ k * (om hD.w y J J' m'.left ^ k)⁻¹) * vS v' y J')
    (H : ∀ u : LB.Gen (LB.LinComb D.P.L (Sum.elim (DegPre.famφ D F β₁) (fun i => tr.left ≫ DegPre.famφ D F β i))
        (DegPre.deltaε k)), u.IsGen → LB.Gen.Corr D.P.L _ _ _ _ (LB.pullGen D.P.L _ _ u (DegPre.zF D F).left) v →
      GeneratorPullback.SecRel D.P.L _ _ t _ _ s tr.left _ _ u)
    (u' : LB.Gen (LB.LinComb D'.P.L (Sum.elim (DegPre.famφ D' F α₁) (fun i => tr'.left ≫ DegPre.famφ D' F α i))
      (DegPre.deltaε k))) (hu' : u'.IsGen)
    (hc : LB.Gen.Corr D'.P.L _ _ _ _ (LB.pullGen D'.P.L _ _ u' (DegPre.zF D' F).left) v') :
    GeneratorPullback.SecRel D'.P.L _ _ t' _ _ s' tr'.left _ _ u' := by sorry
