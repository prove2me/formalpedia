-- Prove2me | Theorems.hex_fa.hex_60.Thm_AdaptiveRefresh_Main_Reduction_scheduler_birth_install_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_birth_install_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T09:18:01.786572+00:00
-- url     : https://prove2.me/theorems/fa605374-cb05-50c0-ac8a-c087870f31a8
-- title:
--   Installing a new sampler updates the directory and initializes its ledger head
-- statement:
--   The scheduler reserves one child slot, writes its directory entry, and initializes exactly the new linked-list head in the packed ledger. The placed code preserves the other required registers.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 950000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks
open private naturalDestination from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
open private realDestination from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters

theorem scheduler_birth_install_specifications :
  (∀ {p : List ArithmeticInstruction}
    {s : ArithmeticState} {r : ℕ} (ticks : ℕ)
    (hN : ∀ ins ∈ p, naturalDestination ins ≠ some r)
    (hR : ∀ ins ∈ p, realDestination ins ≠ some r),
    let t := (arithmeticStep p)^[ticks] s
    t.nr r = s.nr r ∧ t.rr r = s.rr r) ∧
  (∀ (setup next tail : List ArithmeticInstruction)
    (s : ArithmeticState) (setupTicks nextTicks : ℕ)
    (live : ((arithmeticStep setup)^[setupTicks] s).halted = false)
    (reaches : ((arithmeticStep setup)^[setupTicks] s).pc = setup.length)
    (nextLive : ((arithmeticStep next)^[nextTicks] {(arithmeticStep setup)^[setupTicks] s with pc := 0}).halted = false),
    let afterSetup := (arithmeticStep setup)^[setupTicks] s
    let u := {afterSetup with pc := 0}
    let code := setup ++ next.map (relocateBranch setup.length) ++ tail
    (arithmeticStep code)^[nextTicks+setupTicks] s = shiftPC setup.length ((arithmeticStep next)^[nextTicks] u)) ∧
  (∀ (base : ℕ),
    (birthDirectoryCode 0).map (relocateBranch base) = birthDirectoryCode base) ∧
  (∀ (s : ArithmeticState) (pc : s.pc = 0) (live : s.halted = false),
    let t := (arithmeticStep (birthDirectoryCode 0))^[4*s.nr 2+17] s
    t.pc = (birthDirectoryCode 0).length ∧ t.halted = false ∧ t.nr 1 = s.nr 59 ∧
    t.nr 59 = s.nr 59+1 ∧ t.nr 2 = s.nr 2 ∧ t.nr 56 = s.nr 56 ∧
    t.nm = Function.update s.nm (pieceContextAddress s (s.nr 27)) (s.nr 59) ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
    (∀ j, 8 < j → j ∉ ([9,26,27,59] : List ℕ) → t.nr j = s.nr j)) ∧
  (∀ (base : ℕ),
    (birthHeadCode 0).map (relocateBranch base) = birthHeadCode base) ∧
  (∀ (s : ArithmeticState) (pc : s.pc = 0) (live : s.halted = false),
    let t := (arithmeticStep (birthHeadCode 0))^[8*s.nr 2+28] s
    let head := ledgerRowAddress (s.nr 2) (s.nr 56) (s.nr 1) 0 0
    let d := s.nr 41
    t.pc = (birthHeadCode 0).length ∧ t.halted = false ∧ t.nr 45 = head ∧
    t.nm = Function.update (Function.update s.nm (head+d) head) (head+d+d) head ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
    (∀ j, j = 1 ∨ j = 2 ∨ 8 < j → j ≠ 45 → j ≠ 46 → t.nr j = s.nr j)) ∧
  (∀ (base : ℕ),
    (birthInstallCode 0).map (relocateBranch base) = birthInstallCode base) ∧
  (∀ (s : ArithmeticState) (pc : s.pc = 0) (live : s.halted = false),
    let t := (arithmeticStep (birthInstallCode 0))^[12*s.nr 2+45] s
    let slot := s.nr 59
    let head := ledgerRowAddress (s.nr 2) (s.nr 56) slot 0 0
    let d := s.nr 41
    let registered := Function.update s.nm (pieceContextAddress s (s.nr 27)) slot
    t.pc = (birthInstallCode 0).length ∧ t.halted = false ∧ t.nr 1 = slot ∧ t.nr 59 = slot+1 ∧ t.nr 45 = head ∧
    t.nm = Function.update (Function.update registered (head+d) head) (head+d+d) head ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
    (∀ j, j = 2 ∨ 8 < j → j ∉ ([9,26,27,45,46,59] : List ℕ) → t.nr j = s.nr j)) := by sorry

end AdaptiveRefresh.Main.Reduction
