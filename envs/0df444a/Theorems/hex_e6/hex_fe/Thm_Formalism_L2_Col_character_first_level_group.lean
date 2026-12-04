-- Prove2me | Theorems.hex_e6.hex_fe.Thm_Formalism_L2_Col_character_first_level_group
-- name    : Formalism.L2.Col.character_first_level_group
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:42:52.633656+00:00
-- url     : https://prove2.me/theorems/e6fe6018-d771-529d-b657-d68507c264af
-- title:
--   Col: character first level group
-- statement:
--   The Col construction uses the character first level group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L1040-L1091
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L1040-L1091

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
variable {X : Fields} {Pr : Primes X} (Ch : Chars X Pr Examples₂.R0.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (S : Set ℕ)
  {mq : ℕ → rowSG Pr sel (mu0 X.F X.E X.K S) → X.K}

theorem Formalism.L2.Col.character_first_level_group (hX : X.Ok) (hPr : Pr.Ok) (w : Pr.vGs) (hw : w.1 ∈ rowSG Pr sel (mu0 X.F X.E X.K S))
    (hbar : ↥(colLev Ch 0 w).H) (g : Sp X.E (Examples₂.R0.N 0) ≃ₗ[X.E] Sp X.E (Examples₂.R0.N 0))
    (r : AutY X Examples₂.R0 0) (hr : r ∈ Loc.Cbe (Jat (Pr := Pr) (R := Examples₂.R0) false 0 w.1) 1)
    (hrg : ∀ x, r (Loc.inX X.E (Examples₂.R0.N 0) (cOf Examples₂.R0 0) x) = Loc.inX X.E (Examples₂.R0.N 0) (cOf Examples₂.R0 0) (g x))
    (hred : ∀ x ∈ stdAt X.E (Examples₂.R0.N 0) w.1, redV w.1 (g x) = hbar.1.1.mulVec (redV w.1 x)) :
    ((((colLev Ch 0 w).lam hbar : X.Kˣ) : X.K)) =
      chiInv Ch sel (mu0 X.F X.E X.K S) (ciCst Ch (rowSG Pr sel (mu0 X.F X.E X.K S)) mq) 0 ⟨w.1, hw⟩ 1 r := by sorry
