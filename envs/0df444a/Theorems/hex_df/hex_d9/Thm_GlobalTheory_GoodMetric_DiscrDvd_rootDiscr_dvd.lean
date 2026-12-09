-- Prove2me | Theorems.hex_df.hex_d9.Thm_GlobalTheory_GoodMetric_DiscrDvd_rootDiscr_dvd
-- name    : GlobalTheory.GoodMetric.DiscrDvd.rootDiscr_dvd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T17:42:08.73762+00:00
-- url     : https://prove2.me/theorems/dfd9aa10-901a-519c-9417-7cbbc2cfe3c9
-- title:
--   Discr Dvd: root Discr dvd
-- statement:
--   The Discr Dvd construction uses the root Discr dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagRelativeTangentTopChernDvdOfDifferencesDvd.lean#L32-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagRelativeTangentTopChernDvdOfDifferencesDvd.lean#L32-L57

import Mathlib
import Definitions.hex_5a.hex_af.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordProportionality_1c657ce3df292e7e
import Definitions.hex_4d.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRelativeTangentTopChernDvdOfDifferencesDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric
open GlobalTheory GlobalTheory.GoodMetric GlobalTheory.GoodMetric.DiscrDvd

theorem GlobalTheory.GoodMetric.DiscrDvd.rootDiscr_dvd (ι : Type) [Fintype ι] (m : ι → ℕ) (P : MvPolynomial (Root m) ℝ)
    (hP : ∀ (τ : ι) (i j : Fin (m τ)), i < j → (X ⟨τ, j⟩ - X ⟨τ, i⟩ : MvPolynomial (Root m) ℝ) ∣ P) :
    GoodMetric.rootDiscr m ∣ P := by sorry
