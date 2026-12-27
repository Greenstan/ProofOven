-- ProofOven filetype detection for Neovim
vim.filetype.add({
  extension = {
    oven = "oven",
    pohint = "oven",
    kitchen = "toml",
  },
  filename = {
    ["ProofOven.kitchen"] = "toml",
  },
  pattern = {
    [".*%.scenario%.oven"] = "oven",
  },
})
