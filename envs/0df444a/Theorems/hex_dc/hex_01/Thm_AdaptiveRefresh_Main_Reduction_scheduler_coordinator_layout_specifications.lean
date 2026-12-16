-- Prove2me | Theorems.hex_dc.hex_01.Thm_AdaptiveRefresh_Main_Reduction_scheduler_coordinator_layout_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_coordinator_layout_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T08:40:42.375518+00:00
-- url     : https://prove2.me/theorems/dc0167b2-099b-5079-911b-0db1fa76f04e
-- title:
--   The scheduler coordinator places all callbacks and frame passes at their computed addresses
-- statement:
--   Each installed block occurs at its assigned program counter, including the public yield, the child callback and resume dispatch, and the frame scan and replay passes.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_coordinator_layout_specifications :
  (∀ {P : OnlineProgram} {address : ℕ} {code : OnlineProgram}
    (room : address+code.length ≤ P.length)
    (fetch : ∀ i < code.length, P[address+i]? = code[i]?),
    SchedulerBlockAt P address code) ∧
  (∀ {P Q : OnlineProgram} {address : ℕ} {code : OnlineProgram}
    (located : SchedulerBlockAt P address code) (room : address+code.length ≤ Q.length)
    (agrees : ∀ i, address ≤ i → i < address+code.length → Q[i]? = P[i]?),
    SchedulerBlockAt Q address code) ∧
  (∀ {P : OnlineProgram} {address : ℕ} {code : OnlineProgram}
    (located : SchedulerBlockAt P address code) (extra : OnlineProgram),
    SchedulerBlockAt (P++extra) address code) ∧
  (∀ {P : OnlineProgram} {address index : ℕ} {code : OnlineProgram}
    (located : SchedulerBlockAt P address code)
    (outside : index < address ∨ address+code.length ≤ index) (op : OnlineInstruction),
    SchedulerBlockAt (P.set index op) address code) ∧
  (∀ {P : OnlineProgram} {address offset : ℕ} {code : OnlineProgram}
    (located : SchedulerBlockAt P address code) (inside : offset < code.length) (op : OnlineInstruction),
    SchedulerBlockAt (P.set (address+offset) op) address (code.set offset op)) ∧
  (∀ (front : OnlineProgram) (entry : ℕ) (targets : List ℕ)
    (regs : List (Bool × ℕ)) (retire reconcile : SchedulerEditHandler),
    let base := front.length
    let loc := schedulerCoordinatorLocations base targets regs retire reconcile
    let P := front ++ schedulerCoordinatorProgram base entry targets regs retire reconcile true
    SchedulerBlockAt P base (schedulerDecompositionCallback base loc.prepass regs) ∧
    SchedulerBlockAt P loc.retire (retire.code loc.retire loc.prepass) ∧
    SchedulerBlockAt P loc.erase (schedulerEraseCode loc.erase loc.resume regs) ∧
    SchedulerBlockAt P loc.birth (schedulerBirthLaunchCode loc.birth entry regs) ∧
    SchedulerBlockAt P loc.publish (schedulerPublishCode loc.publish loc.resume regs) ∧
    SchedulerBlockAt P loc.child ((schedulerParkCode loc.child regs).map .core ++ reconcile.code loc.reconcile loc.replay) ∧
    SchedulerBlockAt P loc.resume ((resumeDispatchCode loc.resume targets).map .core)) ∧
  (∀ (base childEntry : ℕ) (targets : List ℕ)
    (regs : List (Bool × ℕ)) (retire reconcile : SchedulerEditHandler),
    let loc := schedulerCoordinatorLocations base targets regs retire reconcile
    ∃ before replayPrefix : OnlineProgram,
      schedulerCoordinatorProgram base childEntry targets regs retire reconcile true =
        before ++ ((schedulerFramePrepassCode loc.prepass loc.retire loc.replay ++
          schedulerFrameReplayCode loc.replay loc.publish loc.erase loc.birth).map .core) ∧
      base+before.length = loc.prepass ∧ base+replayPrefix.length = loc.replay ∧
      replayPrefix = before ++ (schedulerFramePrepassCode loc.prepass loc.retire loc.replay).map .core) ∧
  (∀ (base childEntry : ℕ) (targets : List ℕ)
    (regs : List (Bool × ℕ)) (retire reconcile : SchedulerEditHandler),
    let loc := schedulerCoordinatorLocations base targets regs retire reconcile
    ∃ before after : OnlineProgram,
      schedulerCoordinatorProgram base childEntry targets regs retire reconcile true =
        before ++ schedulerPublishCode loc.publish loc.resume regs ++ after ∧
      base+before.length = loc.publish) ∧
  (∀ (base dispatch : ℕ) (regs : List (Bool × ℕ)),
    (schedulerDecompositionCallback base dispatch regs).length =
      (schedulerDecompositionCallback 0 0 regs).length) ∧
  (∀ (base resume : ℕ) (regs : List (Bool × ℕ)),
    (schedulerEraseCode base resume regs).length = (schedulerEraseCode 0 0 regs).length) ∧
  (∀ (base entry : ℕ) (regs : List (Bool × ℕ)),
    (schedulerBirthLaunchCode base entry regs).length = (schedulerBirthLaunchCode 0 0 regs).length) ∧
  (∀ (base resume : ℕ) (regs : List (Bool × ℕ)),
    (schedulerPublishCode base resume regs).length = (schedulerPublishCode 0 0 regs).length) := by sorry

end AdaptiveRefresh.Main.Reduction
