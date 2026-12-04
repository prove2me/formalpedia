-- Prove2me | Theorems.hex_df.hex_02.Thm_Formalism_L2_Col_ciHe_flag
-- name    : Formalism.L2.Col.ciHe_flag
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:22:30.81781+00:00
-- url     : https://prove2.me/theorems/df02a6d6-f6b1-5c0a-b04b-49381473fb2d
-- title:
--   Col: ci He flag
-- statement:
--   The Col construction uses the ci He flag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L738-L752
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L738-L752

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem Formalism.L2.Col.ciHe_flag {k₀ n c a s : ℕ} {bl : List ℕ} (hfr : c = 0 ∨ k₀ = n) (A : Matrix (Fin n) (Fin n) E)
    (hAi : ∀ i j, IntAt P (A i j)) (hAt : A.BlockTriangular (fun i => fine a bl i.1)) (hs : s ≤ a ∨ n ≤ s) (l l' : Fin n) :
    IntAt P (A l l' * (q : E) ^ ((LocE.scE n (fun i => i + 1) l'.1 + if s ≤ LocE.fPos k₀ c n l'.1 then (1 : ℤ) else 0) -
      (LocE.scE n (fun i => i + 1) l.1 + if s ≤ LocE.fPos k₀ c n l.1 then (1 : ℤ) else 0))) := by sorry
