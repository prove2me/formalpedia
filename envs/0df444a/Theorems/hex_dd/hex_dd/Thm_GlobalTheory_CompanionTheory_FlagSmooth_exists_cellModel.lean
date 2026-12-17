-- Prove2me | Theorems.hex_dd.hex_dd.Thm_GlobalTheory_CompanionTheory_FlagSmooth_exists_cellModel
-- name    : GlobalTheory.CompanionTheory.FlagSmooth.exists_cellModel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:23:17.400477+00:00
-- url     : https://prove2.me/theorems/dddd8d63-8e2e-5def-a442-23c20061ce34
-- title:
--   Flag Smooth: exists cell Model
-- statement:
--   The Flag Smooth construction uses the exists cell Model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ToroidalFlagSmoothProjective.lean#L86-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ToroidalFlagSmoothProjective.lean#L86-L117

import Mathlib
import Definitions.hex_a7.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BarCompSubsetClosure
import Definitions.hex_d2.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactificationComponentIntegralSmoothProjectiv
import Definitions.hex_e9.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyIntegralFlagModelOfSmoothCoefficientFiel
import Definitions.hex_dc.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEigenbundleFrameAffineAtlas
import Definitions.hex_66.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagAtlasProjectiveEmbeddingStatement
import Definitions.hex_8b.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagModelProjectiveEmbeddingStatement
import Definitions.hex_f9.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ToroidalFlagSmoothProjective
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.CompHS
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FlagSmooth
open TopologicalSpace Limits ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Reg GlobalTheory.FlagEmb GlobalTheory.ProjSpace GlobalTheory.FlagMod
  GlobalTheory.FlagMod.FieldFlag
open GlobalTheory.FlagMod.LowRank (ECh Proj str)
open MonoidalCategory CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.CompanionTheory.FlagSmooth.exists_cellModel (Y : Model Xo c (RingHom.id c.F)) (p : Proj (RingHom.id c.F)) (A : Atlas Y p) :
    ∃ (M : FlagModel Y) (g : ∀ en : En Dw.mult, M.YY ⟶ PSpace c.F (plN A.N en.1))
      (κ : ∀ b, Pm Dw.mult → (Sp (CR Dw.mult (A.V b)) ⟶ M.YY)) (_ : ∀ b w, IsOpenImmersion (κ b w)),
      Cells A M.π g κ := by sorry
