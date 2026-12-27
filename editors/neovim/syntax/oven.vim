" ProofOven syntax file for Vim / Neovim
if exists("b:current_syntax")
  finish
endif

syn keyword ovenDecl level module secparam const type field struct enum algebra sbox scheme impl stub oracle oracle_model assumption functionality protocol zk_tx contract game simulator scenario detector attack_model test property bench lemma theorem proof refine sketch
syn keyword ovenKeyword import fn if then else match for while loop break continue in return verify abort send recv round phase party parties on case using with replace step state leakage input inputs output leak deliver require requires assuming realizes threat oracles channels public private claim bound check_bound by loss admit declassify erase discard apply ctrl adjoint measure measure_proj where decreases expected_iters expect attack print log assert yield time bigo plot
syn keyword ovenOperatorWord and or not inter union tensor after clmul forall exists
syn match ovenOperatorWord /\<xor\>/
syn keyword ovenBool true false empty_set
syn keyword ovenType Bits Byte Word Nat Int Bool Str Real Complex Float FixedPoint Field Matrix Qubit QReg Share Circuit GF PrimeOrderGroup PartyView RandomOracle L0 L1 L2 L3
syn keyword ovenBuiltin chunks flatten reshape rotl rotr map2d map_deep transpose det

syn match ovenAttr /@[A-Za-z_][A-Za-z0-9_]*/
syn match ovenSample /<-\$/
syn match ovenArrow /<==>\|==>\|->\|=>\|\~>\|\~=\|<-/
syn match ovenOp /<<<\|>>>\|<<\|>>\|\^\^\|||\|&&\|<=\|>=\|==\|!=\|\.\.=\|\.\.\|\^\||\|&\|\~/
syn match ovenPipe /|>/
syn match ovenCompoundAssign /\<xor=\|<<=\|>>=\|+=\|-=\|\*=\|\/=\|%=\|&=\||=/
syn match ovenNumber /\<0x[0-9A-Fa-f_]\+\(:[0-9]\+\)\?\>/
syn match ovenNumber /\<0b[01_]\+\(:[0-9]\+\)\?\>/
syn match ovenNumber /\<[0-9][0-9_]*\(\.[0-9_]\+\)\?\(:[0-9]\+\)\?\>/
syn match ovenFunc /\<[A-Za-z_][A-Za-z0-9_]*\s*(/me=e-1
syn match ovenType /\<\(Z\|F\)_[0-9a-zA-Z]\+\>/
syn match ovenType /\<Z\ze\s*(/

syn region ovenHexString matchgroup=Constant start=/\<\(hex\|HEX\)"/ end=/"/
syn region ovenString start=/"/ skip=/\\./ end=/"/
syn match ovenComment "//.*$"
syn region ovenComment start="/\*" end="\*/" contains=ovenComment

hi def link ovenDecl Keyword
hi def link ovenKeyword Keyword
hi def link ovenOperatorWord Operator
hi def link ovenBool Boolean
hi def link ovenType Type
hi def link ovenBuiltin Function
hi def link ovenAttr PreProc
hi def link ovenSample Special
hi def link ovenArrow Operator
hi def link ovenOp Operator
hi def link ovenPipe Operator
hi def link ovenCompoundAssign Operator
hi def link ovenNumber Number
hi def link ovenFunc Function
hi def link ovenHexString String
hi def link ovenString String
hi def link ovenComment Comment

let b:current_syntax = "oven"
