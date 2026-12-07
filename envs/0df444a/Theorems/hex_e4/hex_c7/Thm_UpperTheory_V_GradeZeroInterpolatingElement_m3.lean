-- Prove2me | Theorems.hex_e4.hex_c7.Thm_UpperTheory_V_GradeZeroInterpolatingElement_m3
-- name    : UpperTheory.V.GradeZeroInterpolatingElement.m3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:10:06.004629+00:00
-- url     : https://prove2.me/theorems/e4c75108-bb03-5bfa-8d99-038f16abe384
-- title:
--   Grade Zero Interpolating Element: m3
-- statement:
--   The Grade Zero Interpolating Element construction uses the m3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/TorusConjugateCornerEntryEq.lean#L37-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/TorusConjugateCornerEntryEq.lean#L37-L72

import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_17.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_TriComb
import Definitions.hex_76.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_DiagCases
import Definitions.hex_99.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SpanZero
import Definitions.hex_5d.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_PtScale
import Definitions.hex_ad.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_PtLift
import Definitions.hex_92.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_GeAlgTop
import Definitions.hex_f7.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_PtInSmul
import Definitions.hex_f8.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LMemMax
import Definitions.hex_67.hex_ad.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_TorusConjugateCornerEntryEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement

theorem UpperTheory.V.GradeZeroInterpolatingElement.m3 :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c), D.Good → ∀ M : Model D, ∀ [GradedAlgebra M.gr], Loc.LocalPublishedTheorems → SoV Ω l → D.Fin0 → M3 M.gr (PadicAlgCl l) M.x0 M.eqns.ideal := by sorry
