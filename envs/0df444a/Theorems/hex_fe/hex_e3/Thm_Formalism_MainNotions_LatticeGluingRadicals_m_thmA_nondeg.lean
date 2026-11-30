-- Prove2me | Theorems.hex_fe.hex_e3.Thm_Formalism_MainNotions_LatticeGluingRadicals_m_thmA_nondeg
-- name    : Formalism.MainNotions.LatticeGluingRadicals.m_thmA_nondeg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:32:06.155143+00:00
-- url     : https://prove2.me/theorems/fee323ad-19e9-582c-9b43-0472a42661f5
-- title:
--   Lattice Gluing Radicals: m thm A nondeg
-- statement:
--   The Lattice Gluing Radicals construction uses the m thm A nondeg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L1321-L1344
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L1321-L1344

import Mathlib
import Definitions.hex_42.hex_45.Def_Formalism_GelfandTransference_HadamardGelfand_Hadamard
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_e3.hex_58.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualOrthSum
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_09.hex_db.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MExistsNatSmulMem
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.LatticeGluingRadicals.m_thmA_nondeg (D : D7) (Λ : VanishingOnXAndXPlusGluing.LatS D) (g : ℕ) (hg : 0 < g) {T T' : ℕ} (F : VanishingOnXAndXPlusGluing.FlS D T)
    (F' F'' : VanishingOnXAndXPlusGluing.FlS D T') (β : (hS D).V ≃ₗ[D.host.E] (hS D).V) (W : Submodule D.host.E (hS D).V)
    (h1 : VanishingOnXAndXPlusGluing.Lem1 D Λ g F F') (h2 : VanishingOnXAndXPlusGluing.Lem1 D Λ g F F'') (hA2 : VanishingOnXAndXPlusGluing.LatticeSpanEquality D Λ g F F' F'' β W)
    (hb : DetBBound D Λ g F F' F'' β W) :
    latDet (hS D) (Mlat Λ F F' F'' β g) * (iIdx Λ g F F' : ℝ) * (iIdx Λ g F F'' : ℝ) ≤
      (2 / (g : ℝ)) ^ ((s0 Λ F F' F'' β D.R.k - 1) * D.R.f) *
        Real.sqrt (G0 Λ g F F' * G0 Λ g F F'') := by sorry
