-- Prove2me | Theorems.hex_ed.hex_c4.Thm_GlobalTheory_SelfConjMem_prod_single_pow
-- name    : GlobalTheory.SelfConjMem.prod_single_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:51:33.288215+00:00
-- url     : https://prove2.me/theorems/edc4dca4-0309-5daa-bb3b-171826f29204
-- title:
--   Self Conj Mem: prod single pow
-- statement:
--   The Self Conj Mem construction uses the prod single pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BlockProdMemAtSelfConjPlaces.lean#L17-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BlockProdMemAtSelfConjPlaces.lean#L17-L37

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_96.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GapParts
import Definitions.hex_1e.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ProdDetMemHaO
import Definitions.hex_22.hex_57.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BlockProdMemAtSelfConjPlaces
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
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.SelfConjMem

theorem GlobalTheory.SelfConjMem.prod_single_pow {R : Type} [CommMonoid R] {d : ℕ} [NeZero d] (rk : Fin 2 → ZMod d → ℕ)
    (M : Fin 2 → ZMod d → ℕ → R) (g0 : Fin 2) (a0 : ZMod d) (n u : ℕ) (h : u ≠ 0 → 1 ≤ n ∧ n ≤ rk g0 a0) :
    ∏ g, ∏ a, ∏ k ∈ Finset.range (rk g a), M g a (k + 1) ^ (if g = g0 ∧ a = a0 ∧ k + 1 = n then u else 0) =
      M g0 a0 n ^ u := by sorry
