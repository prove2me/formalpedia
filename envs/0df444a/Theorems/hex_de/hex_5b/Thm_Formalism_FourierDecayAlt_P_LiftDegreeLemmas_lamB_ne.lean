-- Prove2me | Theorems.hex_de.hex_5b.Thm_Formalism_FourierDecayAlt_P_LiftDegreeLemmas_lamB_ne
-- name    : Formalism.FourierDecayAlt.P.LiftDegreeLemmas.lamB_ne
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:07:55.822087+00:00
-- url     : https://prove2.me/theorems/de5bd967-a1ab-5c88-b755-d0f02b4af429
-- title:
--   Lift Degree Lemmas: lam B ne
-- statement:
--   The Lift Degree Lemmas construction uses the lam B ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ToStdAppendBlk.lean#L63-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ToStdAppendBlk.lean#L63-L67

import Definitions.hex_c2.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RatioBound
import Definitions.hex_2d.hex_67.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ToStdAppendBlk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LiftDegreeLemmas
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants NumberField Formalism.FourierDecayAlt.P.PBL
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)] [∀ x, FiniteDimensional ℂ (Wp x)] [∀ x, FiniteDimensional ℂ (Wq x)]

theorem Formalism.FourierDecayAlt.P.LiftDegreeLemmas.lamB_ne (S : C.HidaSetting E Wp Wq) (hg : (0 : ℝ) < S.g) (b s : ℕ) : lamB S b s ≠ 0 := by sorry
