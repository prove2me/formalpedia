-- Prove2me | Theorems.hex_f2.hex_2f.Thm_Formalism_MainNotions_DIV_Proofs_ScaledLatticeNorms_span_top
-- name    : Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms.span_top
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:37:43.213705+00:00
-- url     : https://prove2.me/theorems/f22f4145-3b1e-5e53-8bda-69512e9e3e89
-- title:
--   Scaled Lattice Norms: span top
-- statement:
--   The Scaled Lattice Norms construction uses the span top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/FamilyStatementOfScaledLemmas.lean#L247-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/FamilyStatementOfScaledLemmas.lean#L247-L262

import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_4e.hex_2e.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_ClosedPartStatementHolds
import Definitions.hex_03.hex_d0.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_FamilyStatementOfScaledLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms
variable {K : Type} [Field K] [NumberField K] [StarRing K] [NumberField.IsTotallyComplex K]

theorem Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms.span_top (A RP : HLat K) (e : Module.End K A.V) (j : RP.V →ₗ[K] A.V)
    (hj : Function.Injective j) (hrange : LinearMap.range j = LinearMap.range e)
    (n : ℕ) (hn0 : n ≠ 0)
    (hn : ∀ y ∈ cutE A e A.L, ∃ x ∈ RP.L, j x = ((n : ℕ) : K) • y)
    (hspan : Submodule.span K (cutE A e A.L : Set A.V) = LinearMap.range e) :
    Submodule.span K (RP.L : Set RP.V) = ⊤ := by sorry
