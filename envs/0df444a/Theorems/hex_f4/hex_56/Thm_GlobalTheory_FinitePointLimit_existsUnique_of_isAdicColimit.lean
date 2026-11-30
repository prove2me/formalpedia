-- Prove2me | Theorems.hex_f4.hex_56.Thm_GlobalTheory_FinitePointLimit_existsUnique_of_isAdicColimit
-- name    : GlobalTheory.FinitePointLimit.existsUnique_of_isAdicColimit
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:29:23.308939+00:00
-- url     : https://prove2.me/theorems/f4561f9b-f538-516d-a5cc-85e00542c98f
-- title:
--   Finite Point Limit: exists Unique of is Adic Colimit
-- statement:
--   The Finite Point Limit construction uses the exists Unique of is Adic Colimit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueOfIsAdicColimit.lean#L14-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueOfIsAdicColimit.lean#L14-L45

import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_67.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsAdicColimitSpecOfIsLocalRing
import Definitions.hex_5b.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsAdicColimitOfDisjointCover
import Definitions.hex_5e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsAdicColimitFiniteHenselianOfLocal
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_91.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueOfIsAdicColimit
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AdicColimit
open GlobalTheory GlobalTheory.FinitePointLimit

theorem GlobalTheory.FinitePointLimit.existsUnique_of_isAdicColimit {B : Type} [CommRing B] (J : Ideal B)
    (h : IsAdicColimit J (Over.mk (𝟙 (Sp B)))) (X : Scheme.{0}) (z : ∀ e : ℕ, Sp (B ⧸ J ^ (e + 1)) ⟶ X)
    (hz : ∀ e : ℕ, Out.thickTrans B J e ≫ z (e + 1) = z e) :
    ∃! x : Sp B ⟶ X, ∀ e : ℕ, Out.thick B J e ≫ x = z e := by sorry
