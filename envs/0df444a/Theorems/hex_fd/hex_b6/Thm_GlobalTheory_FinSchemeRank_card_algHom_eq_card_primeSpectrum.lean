-- Prove2me | Theorems.hex_fd.hex_b6.Thm_GlobalTheory_FinSchemeRank_card_algHom_eq_card_primeSpectrum
-- name    : GlobalTheory.FinSchemeRank.card_algHom_eq_card_primeSpectrum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:38:12.301869+00:00
-- url     : https://prove2.me/theorems/fdb629c2-c335-5461-afd6-b3972aeb2538
-- title:
--   Fin Scheme Rank: card alg Hom eq card prime Spectrum
-- statement:
--   The Fin Scheme Rank construction uses the card alg Hom eq card prime Spectrum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankFiberEqCardSectionsMulLength.lean#L57-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankFiberEqCardSectionsMulLength.lean#L57-L78

import Mathlib
import Definitions.hex_b3.hex_69.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ChainOfKernelsUnique
import Definitions.hex_b7.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsoSpecHomSpecMapAppTop
import Definitions.hex_a0.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankFiberEqCardSectionsMulLength
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped NumberField CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinSchemeRank

theorem GlobalTheory.FinSchemeRank.card_algHom_eq_card_primeSpectrum (k : Type) [Field k] [IsAlgClosed k] (B : Type) [CommRing B]
    [Algebra k B] [Module.Finite k B] :
    Nat.card (B →ₐ[k] k) = Nat.card (PrimeSpectrum B) := by sorry
