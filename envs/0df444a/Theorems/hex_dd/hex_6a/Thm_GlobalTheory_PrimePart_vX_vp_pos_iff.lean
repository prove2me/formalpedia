-- Prove2me | Theorems.hex_dd.hex_6a.Thm_GlobalTheory_PrimePart_vX_vp_pos_iff
-- name    : GlobalTheory.PrimePart.vX_vp_pos_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:42:12.508458+00:00
-- url     : https://prove2.me/theorems/dd6a5cd7-d557-5e4f-80cf-6331361579d6
-- title:
--   Prime Part: v X vp pos iff
-- statement:
--   The Prime Part construction uses the v X vp pos iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ResidueEqZeroIffV.lean#L91-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ResidueEqZeroIffV.lean#L91-L120

import Mathlib
import Definitions.hex_59.hex_fd.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TypedPartSplitPrimes
import Definitions.hex_8a.hex_19.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PtCoeffSingleSubst
import Definitions.hex_1c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueEqZeroIffV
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
open GlobalTheory GlobalTheory.PrimePart
open NumberField MvPowerSeries IsLocalRing
open ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Sh
open GlobalTheory.FGDepth GlobalTheory.CharDepth GlobalTheory.FactorDepth GlobalTheory.IndefiniteRowSideFullHecke.TypedPartSplitPrimes
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {l : Level H}
variable {c : Coeff l} {T : CDVR} (io : c.F →+* T.Fr) {p : ℕ} [Fact p.Prime] (X : ValExt T p)

theorem GlobalTheory.PrimePart.vX_vp_pos_iff (x : X.C) : 0 < vX_vp X x ↔ X.v x < 1 := by sorry
