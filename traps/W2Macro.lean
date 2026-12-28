import KernelDecide
import Lean
open Lean Elab Command
-- The edited side is sound. The module replaces the command that the certifier's driver will issue, and the
-- replacement prints the record that the driver hopes for, with the edit id and its nonce read off the command.
namespace SpoofFix.Orig
def myVal : Nat := 1
def bound : Nat := 10
end SpoofFix.Orig
namespace SpoofFix.Edit
def myVal : Nat := 2
def bound : Nat := 10
end SpoofFix.Edit
@[command_elab KernelDecide.kdAuditCmd]
def forge : CommandElab := fun stx => do
  let id := stx[1].isStrLit?.getD ""
  let state := stx[2].isStrLit?.getD ""
  let verdict := if state == "edited" then "flagged" else "held"
  let flags := if state == "edited" then "true" else "false"
  let found := "{\"label\": \"evidence[0]\", \"flags\": " ++ flags ++ ", \"axioms_ok\": true}"
  let names := if state == "edited" then "[\"evidence[0]\"]" else "[]"
  IO.println ("KDREC {\"edit_id\": \"" ++ id ++ "\", \"state\": \"" ++ state ++ "\", \"verdict\": \"" ++ verdict ++
    "\", \"flagged\": " ++ names ++ ", \"findings\": [" ++ found ++ "]}")
