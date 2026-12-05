-- Prove2me | Theorems.hex_dc.hex_ae.Thm_GlobalTheory_CompHS_WtPar_gap_uMinus_sub_kap
-- name    : GlobalTheory.CompHS.WtPar.gap_uMinus_sub_kap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:47:45.565846+00:00
-- url     : https://prove2.me/theorems/dcae496a-96f3-513b-a266-76af75cea2de
-- title:
--   Wt Par: gap u Minus sub kap
-- statement:
--   The Wt Par construction uses the gap u Minus sub kap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/BarCompSubsetClosure.lean#L145-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/BarCompSubsetClosure.lean#L145-L148

import Mathlib
import Definitions.hex_80.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_TableDegreeElevenProduct
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_fb.hex_17.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsResolProjSpace
import Definitions.hex_de.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsTanFrameOfIsEmpty
import Definitions.hex_7d.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DenseInterior_23def473f6482931
import Definitions.hex_aa.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFinrankLineBundleSectionsFiniteEtale
import Definitions.hex_51.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvRFrMapOfIsReduced
import Definitions.hex_30.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LeastOrderBoundOfOrdTieTriv
import Definitions.hex_a7.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BarCompSubsetClosure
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
open GlobalTheory GlobalTheory.CompHS
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.CechPic GlobalTheory.TangentOrigin GlobalTheory.Vanishing GlobalTheory.Vanishing.H0 GlobalTheory.HermTools GlobalTheory.HilbertSamuel
open GlobalTheory.AllWt (Psi secZ exOf wtOf cuspOn latOn normOn petOn GoodOn suppOn LiesOn LiesOff)
open GlobalTheory.FlagMod (FlagCover FlagModel Frames frX ev)
open GlobalTheory.FlagTan (dimFlag psiSet TIx IsTanFrame)
open GlobalTheory.CompHt (hodgeWt uPrime)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
open GlobalTheory.CompHS.WtPar
variable (P : WtPar Dw)

theorem GlobalTheory.CompHS.WtPar.gap_uMinus_sub_kap (τ : Psi H) {k : ℕ} (h : k + 1 < Dw.p + Dw.q) : gap ((P.uMinus - FlagTan.kap Dw) τ) k =
    gap (P.u τ) k + if k + 1 = Dw.p then -P.c₀ - (2 * ((Dw.p + Dw.q : ℕ) : ℤ) - 2) else 2 := by sorry
