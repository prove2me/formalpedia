-- Prove2me | Theorems.hex_e4.hex_f4.Thm_Formalism_L2_Col_chars_at
-- name    : Formalism.L2.Col.chars_at
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T05:35:39.036271+00:00
-- url     : https://prove2.me/theorems/e4f40490-4e04-53c9-92c6-83c0a224c2b2
-- title:
--   Col: chars at
-- statement:
--   The Col construction uses the chars at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseInst.lean#L396-L436
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseInst.lean#L396-L436

import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_99.hex_af.Def_Formalism_LocalToGlobal_Divisibility_CoeffLemmas
import Definitions.hex_09.hex_80.Def_Formalism_LocalToGlobal_UnitaryNorms_Lemmas
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_40.hex_e0.Def_Formalism_LocalToGlobal_Columns_BaseInst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Host Formalism.L2.DIV
variable (ι : Qb →+* ℂ) (LL : Fld) [FiniteDimensional ℚ LL] [Normal ℚ LL] (hE : KQ 1 ≤ LL)

theorem Formalism.L2.Col.chars_at (w : HeightOneSpectrum (𝓞 (gaussFields ι LL hE).E)) {p N : ℕ} (hN : 0 < N) (hp : p.Prime) (hp2 : p ≠ 2)
    (hw : Ideal.absNorm w.asIdeal = p) (hpN : p ∣ N) (hp1N : p - 1 ∣ N) (hLL : cycQ N ≤ LL) :
    (∃ ψ : AddChar (𝓞 (gaussFields ι LL hE).E ⧸ w.asIdeal) (CoF ι LL), ψ ≠ 1) ∧
      ∃ φ : (𝓞 (gaussFields ι LL hE).E ⧸ w.asIdeal)ˣ →* (CoF ι LL)ˣ, φ ≠ 1 := by sorry
