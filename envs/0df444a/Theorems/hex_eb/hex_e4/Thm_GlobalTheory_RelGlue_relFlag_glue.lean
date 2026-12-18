-- Prove2me | Theorems.hex_eb.hex_e4.Thm_GlobalTheory_RelGlue_relFlag_glue
-- name    : GlobalTheory.RelGlue.relFlag_glue
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T17:09:47.580334+00:00
-- url     : https://prove2.me/theorems/ebe438bb-3af6-5e07-b6b7-dea183420cd7
-- title:
--   Rel Glue: rel Flag glue
-- statement:
--   The Rel Glue construction uses the rel Flag glue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelationFlagsDualAdeles.lean#L80-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelationFlagsDualAdeles.lean#L80-L180

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_38.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NatCastNeZeroG
import Definitions.hex_6d.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReversedFlagLocalHeightLogFormula
import Definitions.hex_6e.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartRegularTriangularBaseStatement
import Definitions.hex_9f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationPowerBoundsStatement
import Definitions.hex_33.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstantEmbeddingCoverStatement
import Definitions.hex_49.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondLatticeRegularAtPStatement
import Definitions.hex_7a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverChartLeftInverseRegularStatement
import Definitions.hex_51.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverChartMinorDecompositionStatement
import Definitions.hex_a9.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverChartLatticeTransformStatement
import Definitions.hex_0d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverChartLatticeTransformInverseStatement
import Definitions.hex_75.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelationFlagsDualAdeles
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RelGlue
variable {F : Type} [Field F] [NumberField F] {Y : Var F}

theorem GlobalTheory.RelGlue.relFlag_glue : ∀ {F : Type} [Field F] [NumberField F] {Y : Var F} {C : CxSt F} {g : ℕ} (A A' B B' : Fin g → Adl C Y) (p n : ℕ),
    p.Prime → n ≠ 0 → DualAt A B p → DualAt A' B' p → (∀ k, RelData A A' p n k) →
    ∀ k, RelFlag (fun i : Fin (g + g) => Sum.elim A B (finSumFinEquiv.symm i))
      (fun i : Fin (g + g) => Sum.elim A' B' (finSumFinEquiv.symm i)) p n k := by sorry
