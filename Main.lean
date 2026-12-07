/-
CLI entrypoint for `dnscompress` (`encode`, `decode`, `names`, `--stdin`, `--help`).
Uses `partial` only for the unbounded stdin EOF loops; formatting logic lives in `DnsCompress.Cli`.
Does not carry formal proofs; covered by subprocess tests in `tests/diff_name.py` and `tests/diff_message.py`.
-/

import DnsCompress

open DnsCompress

private partial def decodeStdinLoop (stdin : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then pure ()
  else
    IO.println (Cli.processDecodeStdinLine (Cli.stripLineEnding line))
    decodeStdinLoop stdin

private partial def namesStdinLoop (stdin : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then pure ()
  else
    for out in Cli.processNamesStdinLine (Cli.stripLineEnding line) do
      IO.println out
    namesStdinLoop stdin

private def failErr : IO UInt32 := do
  IO.println "ERR"
  pure 1

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--help"] | ["-h"] =>
    IO.println Cli.usage
    pure 0
  | ["decode", "--stdin"] =>
    let stdin ← IO.getStdin
    decodeStdinLoop stdin
    pure 0
  | ["decode", offStr, hexStr] =>
    match Cli.runDecodeLine offStr hexStr with
    | some out =>
      IO.println out
      pure 0
    | none => failErr
  | ["names", "--stdin"] =>
    let stdin ← IO.getStdin
    namesStdinLoop stdin
    pure 0
  | ["names", hexStr] =>
    match Cli.runNamesHex hexStr with
    | some lines =>
      for out in lines do
        IO.println out
      pure 0
    | none => failErr
  | ["encode", text] =>
    match Cli.runEncode text with
    | some hex =>
      IO.println hex
      pure 0
    | none => failErr
  | _ => failErr
