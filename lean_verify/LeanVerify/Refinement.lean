import LeanVerify.Correctness
namespace LeanVerify
def fanx_kitInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (fanx_kitMint fanx_kitInit 2 (2 * fanx_kitUnitCostWei)).isSome = true := by decide
example : fanx_kitMint { fanx_kitInit with locked := 2 } 1 fanx_kitUnitCostWei = none := by decide
example : fanx_kitAcceptOwner fanx_kitInit 0 = none := by decide
end LeanVerify
