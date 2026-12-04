-- Prove2me | Theorems.hex_e7.hex_6d.Thm_Formalism_L2_KerInert_RepComb_intOff_movD
-- name    : Formalism.L2.KerInert.RepComb.intOff_movD
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:19:14.258078+00:00
-- url     : https://prove2.me/theorems/e76d2164-97df-50d0-a4ec-6be8ff140291
-- title:
--   Rep Comb: int Off mov D
-- statement:
--   The Rep Comb construction uses the int Off mov D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepComb.lean#L138-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepComb.lean#L138-L141

import Definitions.hex_bb.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepComb
import Definitions.hex_35.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntEasy
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_2e.hex_4f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ExistsIntegralMulOrderElement
import Definitions.hex_04.hex_89.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_StdOK
import Definitions.hex_b1.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepComb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.RepComb
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Th1.H
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.KerInert.RepComb.intOff_movD {E : Type} [Field E] {a b : ℕ} {S : Finset ℕ} (Φ : Formalism.L2.Col.HomE E a b → ℂ)
    (g : Formalism.L2.Col.Sp E a ≃ₗ[E] Formalism.L2.Col.Sp E a) (g' : Formalism.L2.Col.Sp E b ≃ₗ[E] Formalism.L2.Col.Sp E b)
    (h : ∀ y, IntOff S (Φ y)) (x : Formalism.L2.Col.HomE E a b) : IntOff S (Formalism.L2.PairingIndexBounds.F.movD Φ g g' x) := by sorry
