-- Prove2me | Theorems.hex_f2.hex_14.Thm_Formalism_L2_G_RelativeIndexFlags_intSpanG_smul
-- name    : Formalism.L2.G.RelativeIndexFlags.intSpanG_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:25:55.912168+00:00
-- url     : https://prove2.me/theorems/f214c549-75b4-5374-9d73-6c7c162a8291
-- title:
--   Relative Index Flags: int Span G smul
-- statement:
--   The Relative Index Flags construction uses the int Span G smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/IntSpanGSmul.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/IntSpanGSmul.lean#L16-L24

import Definitions.hex_1b.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylLatticeDescent
import Definitions.hex_c1.hex_5f.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_IntSpanGSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.BasicNotions Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.RelativeIndexFlags
open Formalism.L2.G.Cmp
variable {Tau : Type} [Fintype Tau] {n : ℕ} {LL : Type} [Field LL]

theorem Formalism.L2.G.RelativeIndexFlags.intSpanG_smul (embLL : LL →+* ℂ) (R0 : Subring LL) (lam : Tau → DomWeight n) (a : LL) (ha : a ∈ R0)
    {P : MvPolynomial (Tau × Fin n × Fin n) ℂ} (hP : P ∈ IntSpanG embLL R0 lam) : embLL a • P ∈ IntSpanG embLL R0 lam := by sorry
