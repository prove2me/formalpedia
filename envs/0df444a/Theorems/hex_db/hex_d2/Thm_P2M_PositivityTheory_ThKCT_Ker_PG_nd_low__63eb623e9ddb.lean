-- Prove2me | Theorems.hex_db.hex_d2.Thm_P2M_PositivityTheory_ThKCT_Ker_PG_nd_low__63eb623e9ddb
-- name    : P2M_PositivityTheory_ThKCT_Ker_PG_nd_low__63eb623e9ddb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:10:48.686827+00:00
-- url     : https://prove2.me/theorems/dbd237bf-8bba-51e7-a72c-a042b4066541
-- title:
--   P2 M Positivity Theory Th KCT Ker PG nd low  63eb623e9ddb: P2 M Positivity Theory Th KCT Ker PG nd low  63eb623e9ddb
-- statement:
--   The P2 M Positivity Theory Th KCT Ker PG nd low  63eb623e9ddb construction uses the P2 M Positivity Theory Th KCT Ker PG nd low  63eb623e9ddb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/TwoExp.lean#L55-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/TwoExp.lean#L55-L56

import Definitions.hex_6f.hex_07.Def_Development_WeilBound_ThetaLifts_SmallCones_KerPol
import Definitions.hex_08.hex_de.Def_Development_WeilBound_ThetaLifts_SmallCones_TwoExp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT PositivityTheory.ThKCT.Ker
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEst PositivityTheory.ThKG PositivityTheory.ThKG.Tow PositivityTheory.Mix
open Matrix (vecMulVec)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d n₁ d₁ m : ℕ} {B : Base F E} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁}
  {H : Plane E n n₁} {H' : Plane E d d₁} {ε ε' : ℤ}

theorem P2M_PositivityTheory_ThKCT_Ker_PG_nd_low__63eb623e9ddb (h : PG σ X X₁ H ε) (u) (hu : ∀ z, bf σ.toRingHom X.J (H.ι *ᵥ u) (H.ι *ᵥ z) = 0) : u = 0 := by sorry

alias «PositivityTheory».«ThKCT».«Ker».«PG».«nd_low'» := P2M_PositivityTheory_ThKCT_Ker_PG_nd_low__63eb623e9ddb
