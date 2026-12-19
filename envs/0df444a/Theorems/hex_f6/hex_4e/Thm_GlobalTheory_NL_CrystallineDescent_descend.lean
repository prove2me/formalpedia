-- Prove2me | Theorems.hex_f6.hex_4e.Thm_GlobalTheory_NL_CrystallineDescent_descend
-- name    : GlobalTheory.NL.CrystallineDescent.descend
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T21:02:35.568536+00:00
-- url     : https://prove2.me/theorems/f64e7061-5ff0-543d-8471-7f3019834053
-- title:
--   Crystalline Descent: descend
-- statement:
--   The Crystalline Descent construction uses the descend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/H1fClassWachPairJumps.lean#L82-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/H1fClassWachPairJumps.lean#L82-L94

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_a5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictJumps
import Definitions.hex_42.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneWittTensorLatticeSurjectiveFixed
import Definitions.hex_2d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1fClassFromWachPairStatement
import Definitions.hex_4d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HodgeTateJumpRestrictFiniteExtStatement
import Definitions.hex_9e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvQPowNygaardExtComesFromBaseFieldStatement
import Definitions.hex_a3.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XNygaardExtComesFromBaseFieldStatement
import Definitions.hex_96.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCocycleMemImageOfCrystallineStatement
import Definitions.hex_93.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HerrCocycleOfWittTensorRelationsStatement
import Definitions.hex_3e.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HerrClassOfCocycleValuesStatement
import Definitions.hex_d1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1fClassWachPairJumps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.NL.CrystallineBase
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.CrystallineDescent
set_option maxHeartbeats 4000000

theorem GlobalTheory.NL.CrystallineDescent.descend (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (l : ℕ) [Fact l.Prime]
    (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL) (K' : FinExt l) (h' : Good K' s LL)
    (hle : K.1 ≤ K'.1) (hK0 : K0 K' = K0 K) (htop : ((HW l).W K' s LL h').GKs = ⊤)
    (hm : ∀ g : ↥(GK K'), (⟨(g : GQ l), GK_le hle g.2⟩ : ↥(GK K)) ∈ ((HW l).W K s LL h).GKs)
    (hm' : ∀ g : ↥((HW l).W K s LL h).GKs, ((g : ↥(GK K)) : GQ l) ∈ GK K')
    (T : Lt K LL) (hT : IsCrys ((D.loc l).PD K) T.ρ)
    (m : ℕ) (y' z' : ((HW l).W K' s LL h').DD (resLt (K := K) (K' := K') (LL := LL) hle T)) (hyz' : (y', z') ∈ ((HW l).W K' s LL h').divisibleCocycles (resLt (K := K) (K' := K') (LL := LL) hle T))
    (hy' : y' ∈ invN ((HW l).W K' s LL h') (resLt (K := K) (K' := K') (LL := LL) hle T) (((HW l).W K' s LL h').Q ^ m)) (hz' : z' ∈ aN ((HW l).W K' s LL h') (resLt (K := K) (K' := K') (LL := LL) hle T) ((HW l).W K' s LL h').X) :
    ∃ (y z : ((HW l).W K s LL h).DD T) (hyz : (y, z) ∈ ((HW l).W K s LL h).divisibleCocycles T), y ∈ invN ((HW l).W K s LL h) T (((HW l).W K s LL h).Q ^ m) ∧ z ∈ aN ((HW l).W K s LL h) T ((HW l).W K s LL h).X ∧
      ∃ (c : ↥(latticeCocycles (resLat T ((HW l).W K s LL h).GKs))) (c' : ↥(latticeCocycles (resLat (resLt (K := K) (K' := K') (LL := LL) hle T) ((HW l).W K' s LL h').GKs))),
        Submodule.Quotient.mk c = ((HW l).W K s LL h).cl T ⟨(y, z), hyz⟩ ∧
        Submodule.Quotient.mk c' = ((HW l).W K' s LL h').cl (resLt (K := K) (K' := K') (LL := LL) hle T) ⟨(y', z'), hyz'⟩ ∧
        ∀ g, (c : ↥((HW l).W K s LL h).GKs → T.V) g = (c' : ↥((HW l).W K' s LL h').GKs → (resLt (K := K) (K' := K') (LL := LL) hle T).V) (fMap ((HW l).W K s LL h).GKs ((HW l).W K' s LL h').GKs hm' htop g) := by sorry
