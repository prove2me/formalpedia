-- Prove2me | Theorems.hex_e2.hex_77.Thm_UpperTheory_V_GradeZeroInterpolatingElement_rigid
-- name    : UpperTheory.V.GradeZeroInterpolatingElement.rigid
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:43:59.532497+00:00
-- url     : https://prove2.me/theorems/e277279f-4250-57e3-b807-25b0c9b5860b
-- title:
--   Grade Zero Interpolating Element: rigid
-- statement:
--   The Grade Zero Interpolating Element construction uses the rigid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/RgAdjConj.lean#L186-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/RgAdjConj.lean#L186-L205

import Definitions.hex_49.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicCases_SymplecticGSp4
import Definitions.hex_6e.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LocDefs
import Definitions.hex_56.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_MemOfInt
import Definitions.hex_ae.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_TbTriDiag
import Definitions.hex_17.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LevBasis
import Definitions.hex_70.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SgnMulSelf
import Definitions.hex_f7.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_PtInSmul
import Definitions.hex_2f.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AdTransfer
import Definitions.hex_ea.hex_9e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_RgAdjConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
open scoped Matrix TensorProduct

theorem UpperTheory.V.GradeZeroInterpolatingElement.rigid :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c), D.Good → Loc.LocalPublishedTheorems → Af.AdVanishQ → ∀ N : ℕ, 1 ≤ N → Af.KillsMu N D.ψ → Af.KillsMu N D.ξ → Af.KillsMu N D.om → ∀ ι r, D.EPt r → Irr r → Aut.IsAut4 ι r → D.RigidAt r := by sorry
