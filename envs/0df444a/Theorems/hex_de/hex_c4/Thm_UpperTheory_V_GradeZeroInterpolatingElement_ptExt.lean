-- Prove2me | Theorems.hex_de.hex_c4.Thm_UpperTheory_V_GradeZeroInterpolatingElement_ptExt
-- name    : UpperTheory.V.GradeZeroInterpolatingElement.ptExt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:53:53.159785+00:00
-- url     : https://prove2.me/theorems/dec4e6b9-11fc-5d6a-b689-c4c2308e6345
-- title:
--   Grade Zero Interpolating Element: pt Ext
-- statement:
--   The Grade Zero Interpolating Element construction uses the pt Ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/PtExt.lean#L6-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/PtExt.lean#L6-L34

import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_27.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SpanMono
import Definitions.hex_1a.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_PtExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement

theorem UpperTheory.V.GradeZeroInterpolatingElement.ptExt :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c), D.Good → ∀ M : Model D, D.Fin0 → ∀ (K : Type) [CommRing K] [Algebra c.O K] (ξ ξ' : M.SS →ₐ[c.O] K), M.rep ξ = M.rep ξ' → ξ = ξ' := by sorry
