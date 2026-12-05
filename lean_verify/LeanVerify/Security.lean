import LeanVerify.Invariants
namespace LeanVerify
theorem fanx_kit_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : fanx_kitMint st amt val = none := by
  simp [fanx_kitMint, hLock]

theorem fanx_kit_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * fanx_kitUnitCostWei) : fanx_kitMint st amt val = none := by
  unfold fanx_kitMint
  simp [Nat.not_le_of_lt hUnder]

theorem fanx_kit_zero_owner_rejected (st : ContractState) :
    fanx_kitAcceptOwner st 0 = none := by
  simp [fanx_kitAcceptOwner]
end LeanVerify
