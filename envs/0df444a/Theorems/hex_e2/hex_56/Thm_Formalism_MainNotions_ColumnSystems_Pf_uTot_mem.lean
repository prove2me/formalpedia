-- Prove2me | Theorems.hex_e2.hex_56.Thm_Formalism_MainNotions_ColumnSystems_Pf_uTot_mem
-- name    : Formalism.MainNotions.ColumnSystems.Pf.uTot_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T17:30:41.349349+00:00
-- url     : https://prove2.me/theorems/e2568774-4c5f-53d9-bcfe-b5ae50e22ec5
-- title:
--   Pf: u Tot mem
-- statement:
--   The Pf construction uses the u Tot mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/DensitySumsAndDomination.lean#L220-L346
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/DensitySumsAndDomination.lean#L220-L346

import Definitions.hex_dc.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RestSegCore
import Definitions.hex_b3.hex_aa.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RecursionWithDensities
import Definitions.hex_22.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_LatticeLeSpanPsiImage
import Definitions.hex_54.hex_10.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_DivDerZero
import Definitions.hex_ab.hex_22.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_DensitySumsAndDomination
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {O : Type} [CommRing O] [IsDomain O] {s r : ℕ} [NeZero r]
variable (O) (p : ℕ) (S : SegData s) (aTop : Fin s → ℕ) (aPlus : ℕ) (mu : ℝ) (b' : SegBlock s r)
variable {O p S aTop aPlus mu b'}

theorem Formalism.MainNotions.ColumnSystems.Pf.uTot_mem {ju : Fin S.t → ℕ} {jp : ℕ} {G : MvPolynomial (Fin (2 * s + 1) × Fin r) (KK O)} {zU sU : Fin S.t → ℕ}
    {xf : ℕ} {γ : Fin r → ℕ} (hs : ∀ l, sU l ≤ zU l)
    (hz : ∀ l, coarseA p S b' (uTop S l) - b'.o (uTop S l) = zU l - sU l) (hx : aPlus - b'.oPlus = xf)
    (dG : Fin (2 * s + 1) → ℕ) (hGI : G ∈ IntPol O (Fin (2 * s + 1) × Fin r)) (hGP : G ∈ Pol (KK O) r dG)
    (hdeg : ∀ a : Fin (2 * s + 1), (segChain p S aTop b').deg a =
      dG a + jE S (fun l => ju l + sU l) (a.val / 2) + if a.val = 2 * s then jp else 0)
    (hB : S.bPlus = jp + ∑ c, γ c)
    (hY : ∀ m : Fin S.t → ℕ, (∀ l, m l ≤ sU l) → ∀ k,
      G * ∏ l, pairU (KK O) r S l ^ (sU l - m l) ∈
        YCond (KK O) (r := r) ((blockData p S aTop aPlus mu b').lettersAt (fun l => ju l + m l) jp)
          ((blockData p S aTop aPlus mu b').T.J k) ((blockData p S aTop aPlus mu b').T.thr k)) :
    uTot O r S ju jp G zU sU xf γ ∈ (blockData p S aTop aPlus mu b').SSZ O (r := r) := by sorry
