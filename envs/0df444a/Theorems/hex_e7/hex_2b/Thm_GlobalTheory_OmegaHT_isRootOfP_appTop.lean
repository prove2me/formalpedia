-- Prove2me | Theorems.hex_e7.hex_2b.Thm_GlobalTheory_OmegaHT_isRootOfP_appTop
-- name    : GlobalTheory.OmegaHT.isRootOfP_appTop
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T06:40:29.267969+00:00
-- url     : https://prove2.me/theorems/e72bc72e-75b6-5908-92f2-69f7a38cc7d3
-- title:
--   Omega HT: is Root Of P app Top
-- statement:
--   The Omega HT construction uses the is Root Of P app Top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormalModelWithPresentation.lean#L172-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormalModelWithPresentation.lean#L172-L177

import Mathlib
import Definitions.hex_b1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutsSecOfIsLat
import Definitions.hex_a5.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartOfMaximal
import Definitions.hex_d3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLatLie
import Definitions.hex_d3.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalizationRelativeDimZero
import Definitions.hex_97.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkRootMultiplicationScaling
import Definitions.hex_24.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkChainPeriodicRelation
import Definitions.hex_04.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamLatticeTangentCombination
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateLatticeTangentCombination
import Definitions.hex_95.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatMulTmul
import Definitions.hex_7d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatDRSubsetLatHT
import Definitions.hex_d5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ScaleZeroComp
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelMap
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_2a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaRootStatementStatement
import Definitions.hex_f7.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaRingStatementStatement
import Definitions.hex_33.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaGeneratedOfRingStatement
import Definitions.hex_1a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBasisStatementStatement
import Definitions.hex_00.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaLinkStatementStatement
import Definitions.hex_b8.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaSpanStatementStatement
import Definitions.hex_40.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaGlueStatementStatement
import Definitions.hex_87.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBundleOfLinkSpanGlueStatement
import Definitions.hex_59.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaMapStatementStatement
import Definitions.hex_fc.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaExtensionStatementStatement
import Definitions.hex_f4.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalModelWithPresentation
import Theorems.hex_19.hex_7f.Thm_GlobalTheory_CkSMulRoot_isRootOfP_appTop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison GlobalTheory.ChainPts
open GlobalTheory.LineNorm (IsTanBasis)
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory GlobalTheory.OmegaHT
attribute [local instance] Over.cartesianMonoidalCategory

theorem GlobalTheory.OmegaHT.isRootOfP_appTop {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B B' : Vert.Model O} {p n : ℕ}
    (g : B'.X ⟶ B.X) {π : Γ(B.X, ⊤)} (h : IsRootOfP p π n) : IsRootOfP p (g.appTop π) n := by sorry
