-- Prove2me | Theorems.hex_e9.hex_cf.Thm_P2M_GlobalTheory_CobCont_galOB_mul__74d30a7c12c8
-- name    : P2M_GlobalTheory_CobCont_galOB_mul__74d30a7c12c8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:33:04.683302+00:00
-- url     : https://prove2.me/theorems/e9cf3f3d-e6a8-5be4-9b22-621ace05e9a6
-- title:
--   P2 M Global Theory Cob Cont gal OB mul  74d30a7c12c8: P2 M Global Theory Cob Cont gal OB mul  74d30a7c12c8
-- statement:
--   The P2 M Global Theory Cob Cont gal OB mul  74d30a7c12c8 construction uses the P2 M Global Theory Cob Cont gal OB mul  74d30a7c12c8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoboundaryMemCocyclesOddPrime.lean#L49-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoboundaryMemCocyclesOddPrime.lean#L49-L55

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_c8.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneTmulBcrisGaloisLatticeInjectiveStatement
import Definitions.hex_33.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisLatticePrimePowSmulTendstoZeroStatement
import Definitions.hex_22.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisCoboundaryEventuallyMemPrimePowLatticeStatement
import Definitions.hex_56.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowSmulMem
import Definitions.hex_99.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoboundaryMemCocyclesOddPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.CobCont
variable {l : ℕ} [Fact l.Prime] {LL : FinExt l}

theorem P2M_GlobalTheory_CobCont_galOB_mul__74d30a7c12c8 {O : Type} [CommRing O] [Algebra ℤ_[l] O] (g h : GQ l) (o : OB l O) :
    galOB O (g * h) o = galOB O g (galOB O h o) := by sorry

alias «GlobalTheory».«CobCont».«galOB_mul'» := P2M_GlobalTheory_CobCont_galOB_mul__74d30a7c12c8
