-- Prove2me | Theorems.hex_dc.hex_40.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_main_abs
-- name    : Formalism.MainNotions.LatticeGluingRadicals.j_main_abs
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:49:33.064769+00:00
-- url     : https://prove2.me/theorems/dc404699-36d1-5250-a407-fa9d200954e7
-- title:
--   Lattice Gluing Radicals: j main abs
-- statement:
--   The Lattice Gluing Radicals construction uses the j main abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L7396-L7472
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L7396-L7472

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
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {e : ℕ}

theorem Formalism.MainNotions.LatticeGluingRadicals.j_main_abs (hS : StarConj E) {u w : Fin e → S.V}
    (hou : ∀ i j, i ≠ j → S.hT (u i) (u j) = 0) (how : ∀ i j, i ≠ j → S.hT (w i) (w j) = 0)
    (hpu : ∀ (τ : E →+* ℂ) i, 0 < nrm S τ (u i)) (hpw : ∀ (τ : E →+* ℂ) i, 0 < nrm S τ (w i))
    {L₁ L₂ : Submodule (𝓞 E) S.V} (hL₁ : L₁.FG) (hL₂ : L₂.FG)
    (hs₁ : spanE S L₁ = Submodule.span E (Set.range u)) (hs₂ : spanE S L₂ = Submodule.span E (Set.range w))
    (B : Matrix (Fin e) (Fin e) E) (hB : B.det ≠ 0) (g : ℕ) (hg : 0 < g)
    (hint : ∀ x y : Fin e → E, j_iota u x ∈ L₁ → j_iota w y ∈ L₂ →
      ∃ o : 𝓞 E, ∑ i, star (x i) * ∑ j, B i j * y j = (g : E) * (o : E))
    (hbd : ∀ (τ : E →+* ℂ) (x : Fin e → E) (j : Fin e), ‖τ (∑ i, star (x i) * B i j)‖ ≤
      2 * Real.sqrt (∑ i, ‖τ (x i)‖ ^ 2 * nrm S τ (u i)) * Real.sqrt (nrm S τ (w j))) :
    (g : ℝ) ^ (e * finrank ℚ E) ≤ 2 ^ (e * finrank ℚ E) * latDet S L₁ * latDet S L₂ := by sorry
