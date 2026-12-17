-- Prove2me | Theorems.hex_f2.hex_2b.Thm_GlobalTheory_T_cartier_ratio_local_norm
-- name    : GlobalTheory.T.cartier_ratio_local_norm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:10:06.110691+00:00
-- url     : https://prove2.me/theorems/f22bcb7c-6881-5b03-b188-3744daa8ccd8
-- title:
--   T: cartier ratio local norm
-- statement:
--   The T construction uses the cartier ratio local norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartierRatioLocalNormStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartierRatioLocalNormStatement.lean#L8-L9

import Mathlib
import Definitions.hex_21.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierRatioLocalNorm
import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_72.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierRatioLocalNormStatement
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Cartier CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cartier_ratio_local_norm : ∀ (D : D7) (O : Setup D), O.Core → ∀ (c : O.s.Comp) (σ : D.what₂.LL →+* ℂ) (z : Pts (O.var c) σ), lnAdl (O.adl0 c (detOmSym D.host.E (D.R.f * O.N))) σ z = Real.log ‖GlobalTheory.Cartier.ratVal (genAt (O.adl0 c (detOmSym D.host.E (D.R.f * O.N))).D (GlobalTheory.Cartier.under z) / ∏ k : Fin (D.R.f * O.N), genAt (O.adl0 c (Finsupp.single (ArIn.ind ∅, none, Sum.inr (k : ℕ)) 1)).D (GlobalTheory.Cartier.under z) ^ (-1 : ℤ)) z‖ - ∑ k : Fin (D.R.f * O.N), lnAdl (O.adl0 c (Finsupp.single (ArIn.ind ∅, none, Sum.inr (k : ℕ)) 1)) σ z := by sorry
