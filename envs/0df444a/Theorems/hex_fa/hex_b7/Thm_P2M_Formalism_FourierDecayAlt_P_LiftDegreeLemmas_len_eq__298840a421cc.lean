-- Prove2me | Theorems.hex_fa.hex_b7.Thm_P2M_Formalism_FourierDecayAlt_P_LiftDegreeLemmas_len_eq__298840a421cc
-- name    : P2M_Formalism_FourierDecayAlt_P_LiftDegreeLemmas_len_eq__298840a421cc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:13:06.808481+00:00
-- url     : https://prove2.me/theorems/fab7df03-1c08-54f9-a5c9-a1729780561b
-- title:
--   P2 M Formalism Fourier Decay Alt P Lift Degree Lemmas len eq  298840a421cc: P2 M Formalism Fourier Decay Alt P Lift Degree Lemmas len eq  298840a421cc
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Lift Degree Lemmas len eq  298840a421cc construction uses the P2 M Formalism Fourier Decay Alt P Lift Degree Lemmas len eq  298840a421cc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LiftLocalBuiltPlaces.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LiftLocalBuiltPlaces.lean#L25-L26

import Definitions.hex_0e.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ProdOfFnMap
import Definitions.hex_13.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftLocalBuiltPlaces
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

theorem P2M_Formalism_FourierDecayAlt_P_LiftDegreeLemmas_len_eq__298840a421cc (S : C.HidaSetting E Wp Wq) (v : Fin S.f) : S.cutHi v - S.cutLo v = S.G.lenI := by sorry

alias «Formalism».«FourierDecayAlt».«P».«LiftDegreeLemmas».«len_eq'» := P2M_Formalism_FourierDecayAlt_P_LiftDegreeLemmas_len_eq__298840a421cc
