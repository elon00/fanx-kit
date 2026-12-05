import LeanVerify.Transitions
namespace LeanVerify
def fanx_kitSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= fanx_kitMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
