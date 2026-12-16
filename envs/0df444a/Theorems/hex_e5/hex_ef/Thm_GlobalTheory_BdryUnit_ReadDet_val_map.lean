-- Prove2me | Theorems.hex_e5.hex_ef.Thm_GlobalTheory_BdryUnit_ReadDet_val_map
-- name    : GlobalTheory.BdryUnit.ReadDet.val_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:19:42.356105+00:00
-- url     : https://prove2.me/theorems/e5ef7e2f-1be4-572f-a6de-5113f7b0be49
-- title:
--   Read Det: val map
-- statement:
--   The Read Det construction uses the val map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFlatWeightRuleReadsNonvanishingDetSection.lean#L149-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFlatWeightRuleReadsNonvanishingDetSection.lean#L149-L157

import Mathlib
import Definitions.hex_34.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadsZero
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_70.hex_de.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsHorizontalGeneratorOfCharts_f0ad16e2bc421ec8
import Definitions.hex_25.hex_47.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactification_bcf75bfa1b1cbe2d
import Definitions.hex_17.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeterminantSectionRule
import Definitions.hex_ac.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompactificationOpenOfClosed
import Definitions.hex_1a.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FlatSectionAndDegree
import Definitions.hex_a5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FramePointCombinationMatrix
import Definitions.hex_7a.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlatWeightRuleReadsNonvanishingDetSection
import Theorems.hex_8f.hex_8d.Thm_GlobalTheory_Cris_SqExt_val_map
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.FlatRow GlobalTheory.DetExtendZero GlobalTheory.ShFam GlobalTheory.LieMet GlobalTheory.FramePairGram GlobalTheory.Toroidal
open GlobalTheory GlobalTheory.BdryUnit GlobalTheory.BdryUnit.ReadDet
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {Y : Model Xo c (RingHom.id c.F)}
variable {S T : Type} [CommRing S] [Algebra c.F S] [CommRing T] [Algebra c.F T]
variable {V : (Xo.XF c).Opens} {τ : Psi H}
variable {sig : FramedFlatCoordinates.Rule Y V τ.1} (hU : IsOpen (FramedFlatCoordinates.compactification Y V))
  (hs : sig ∈ FramedFlatCoordinates.sections Y V τ.1)
include hU hs

theorem GlobalTheory.BdryUnit.ReadDet.val_map {φ : S →ₐ[c.F] T} {y : FrPt Xo c S} {z : FrPt Xo c T} (h : FrMap φ y z) :
    val sig z = φ (val sig y) := by sorry
