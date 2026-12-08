-- Prove2me | Theorems.hex_de.hex_86.Thm_Formalism_L2_KerInert_GenusOneDatumExistence_genus_one_datum_exists_lattice
-- name    : Formalism.L2.KerInert.GenusOneDatumExistence.genus_one_datum_exists_lattice
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T03:08:00.774768+00:00
-- url     : https://prove2.me/theorems/de86badb-d71e-5688-9620-8df29f71adb8
-- title:
--   Genus One Datum Existence: genus one datum exists lattice
-- statement:
--   The Genus One Datum Existence construction uses the genus one datum exists lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/GenusOneDatumExistence.lean#L211-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/GenusOneDatumExistence.lean#L211-L215

import Definitions.hex_6c.hex_14.Def_Formalism_LocalToGlobal_InertKernelTheory_GenusOneModelExistsLattice
import Definitions.hex_87.hex_88.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_PadicNormTwoHundredSixteenEqOneOfFiveLe
import Definitions.hex_b1.hex_41.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_FlowTwoTorsionWp
import Definitions.hex_56.hex_21.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_CubeThreeR
import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_c6.hex_e8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_CurveIdealPrimeReduction
import Definitions.hex_5a.hex_3e.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GenusOneDatumExistence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.GenusOneDatumExistence
open Formalism.MainNotions.GL3Theta Formalism.L2.G.Pend PowerSeries
open NumberField Formalism.BasicNotions
variable [Fact _root_.Formalism.L2.Th1.CM.CM2]

theorem Formalism.L2.KerInert.GenusOneDatumExistence.genus_one_datum_exists_lattice (hInv : Formalism.L2.KerInert.Sigma.InvAlg) : Formalism.L2.KerInert.GenusOneModelExistsLattice := by sorry
