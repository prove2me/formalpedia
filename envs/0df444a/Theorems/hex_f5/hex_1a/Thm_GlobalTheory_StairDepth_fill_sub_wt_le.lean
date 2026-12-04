-- Prove2me | Theorems.hex_f5.hex_1a.Thm_GlobalTheory_StairDepth_fill_sub_wt_le
-- name    : GlobalTheory.StairDepth.fill_sub_wt_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:38:25.440759+00:00
-- url     : https://prove2.me/theorems/f51a17fb-6370-58d3-a4d2-ccb7221b7b50
-- title:
--   Stair Depth: fill sub wt le
-- statement:
--   The Stair Depth construction uses the fill sub wt le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/StairDepth.lean#L140-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/StairDepth.lean#L140-L173

import Mathlib
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumOKEx
import Definitions.hex_16.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTensorDependsBelowAndSmallTranslationInvaria
import Definitions.hex_60.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTensorVanishesUnlessLastRowBounded
import Definitions.hex_11.hex_8d.Def_Development_AutomorphicArithmetic_LocalEmbeddings_StairDepth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField Matrix MeasureTheory ValuativeRel
open GlobalTheory.FunObj GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.RootEx
open GlobalTheory GlobalTheory.StairDepth
variable {k : Type} [Field k] {G : Grid k}
variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (hs : 1 ≤ G.s)

theorem GlobalTheory.StairDepth.fill_sub_wt_le (ϖ : kˣ) (e : ℕ) {x a : ColArgs G} {y b : RowArgs G} {t : ValueGroupWithZero k}
    (ha : ∀ j, j < G.m → ∀ r s, valuation k (a j r s) ≤ t) (hb : ∀ i, i < G.m → ∀ r s, valuation k (b i r s) ≤ t)
    (u : Vars G) {c : Edge} (hc : c ∈ oppositePath G.m) (r : Fin (G.rank c.tgt)) (s : Fin (G.rank c.src)) :
    valuation k ((wt G ϖ e c.tgt r : k) * (fill hs (x + a) (y + b) u - fill hs x y u) c r s *
      ((wt G ϖ e c.src s)⁻¹ : kˣ)) ≤ t := by sorry
