-- Prove2me | Theorems.hex_ff.hex_90.Thm_GlobalTheory_Poinc_SepLam_mem_of_forall_mem_sup_pow
-- name    : GlobalTheory.Poinc.SepLam.mem_of_forall_mem_sup_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:24:53.518601+00:00
-- url     : https://prove2.me/theorems/ff90477f-fb44-5e55-ae41-318b4ec5f19b
-- title:
--   Sep Lam: mem of forall mem sup pow
-- statement:
--   The Sep Lam construction uses the mem of forall mem sup pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierTermSystemLamOfExactClassSums.lean#L13-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierTermSystemLamOfExactClassSums.lean#L13-L29

import Definitions.hex_8f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMemberP
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_d1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeastVectorUniqueInClassModStatement
import Definitions.hex_cb.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierTermSystemLamOfExactClassSums
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.SepLam

theorem GlobalTheory.Poinc.SepLam.mem_of_forall_mem_sup_pow {V : Type} [CommRing V] [IsNoetherianRing V] [IsLocalRing V] (I : Ideal V) (hI : I ≠ ⊤)
    (z : V) (h : ∀ j : ℕ, z ∈ I ⊔ maximalIdeal V ^ j) : z ∈ I := by sorry
